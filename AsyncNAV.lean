import AsyncNAV.Ledger

/-!
For any accepted trace, the original strike fixes each investor's floor
allocation. Cash, issued shares, residuals and marked assets reconcile
across the whole trace. No EVM authenticity or oracle claim is implied.
-/
namespace AsyncNAV

structure Valid (t : Trace) : Prop where
  header : t.Header
  ledger : Ledger t.venue t.cutoff t.beforeClaims t.opening t.rounds
  fair : ∀ r ∈ t.rounds, r.Fair t.venue
  cash : t.opening.balances.cash + total cashIn t.rounds =
    t.closing.cash + total cashPaid t.rounds + t.closing.heldCash
  shares : t.opening.balances.supply + total sharesPaid t.rounds + t.closing.heldShares =
    t.closing.supply + total sharesIn t.rounds
  nav : (t.opening.balances.assets : Int) + revaluation t.opening.balances.assets t.rounds +
    total cashIn t.rounds = (t.closing.assets : Int) + total cashPaid t.rounds + t.closing.heldCash
  cashDust : t.closing.heldCash + t.rounds.length ≤ total redeemers t.rounds
  shareDust : t.closing.heldShares + t.rounds.length ≤ total subscribers t.rounds

theorem sound {t : Trace} (h : check t = true) : Valid t := by
  rw [check, Bool.and_eq_true, decide_eq_true_eq, scan_iff] at h
  obtain ⟨head, ledger⟩ := h
  refine ⟨head, ledger, ledger.fair, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    obtain ⟨_, _, _, _, _, _, zeroCash, zeroShares, _⟩ := head
    obtain ⟨cash, shares, heldCash, heldShares, nav⟩ := ledger.accrued
    have bounds := ledger.bounds
    simp only [Trace.beforeClaims] at cash shares heldCash heldShares nav
    omega

theorem complete {t : Trace} (h : Valid t) : check t = true :=
  by rw [check, Bool.and_eq_true, decide_eq_true_eq, scan_iff]
     exact ⟨h.header, h.ledger⟩

/-- Signed revaluation equals the change in the externally marked investment
position. Subscriptions, redemptions and dust cancel out of this equation. -/
theorem Valid.valuationChange {t : Trace} (h : Valid t) :
    t.closing.assets = t.closing.cash + t.endValue ∧
    revaluation t.opening.balances.assets t.rounds =
      (t.endValue : Int) - t.opening.position.value := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, opening⟩ := h.header
  have last : t.closing.assets = t.closing.cash + t.endValue := h.ledger.backed opening
  have assets := h.nav
  have cash := h.cash
  unfold Cursor.Backed at opening
  exact ⟨last, by omega⟩

/-- Aggregate-only checks used to exhibit a false positive of a totals-based
reconciliation. This observation does not influence acceptance. -/
def Trace.balanced (t : Trace) : Bool :=
  decide (t.opening.balances.cash + total cashIn t.rounds =
    t.closing.cash + total cashPaid t.rounds + t.closing.heldCash ∧
    t.opening.balances.supply + total sharesPaid t.rounds + t.closing.heldShares =
    t.closing.supply + total sharesIn t.rounds ∧
    (t.opening.balances.assets : Int) + revaluation t.opening.balances.assets t.rounds +
    total cashIn t.rounds = (t.closing.assets : Int) + total cashPaid t.rounds + t.closing.heldCash)

theorem Valid.balances {t : Trace} (h : Valid t) : t.balanced = true :=
  decide_eq_true ⟨h.cash, h.shares, h.nav⟩

structure Drift where
  request : Nat
  epoch : Nat
  booked : Nat
  paid : Nat
  repriced : Nat
deriving DecidableEq

/-- Hypothetical payment if an accountant fed the wrong booked price
back into the allocator. This diagnostic never replaces the receipt. -/
def Order.drift (buy : Bool) (o : Order) : Drift :=
  let shares := o.booking.supply + virtualShares
  let assets := o.booking.nav + 1
  let rate : Rate := if buy then ⟨shares, assets⟩ else ⟨assets, shares⟩
  ⟨o.requestedAt, o.epoch, o.booking.epoch, o.claim.paid, rate.quote o.quantity⟩

def stale (o : Order) : Bool := decide (o.booking.epoch ≠ o.epoch)

def Trace.drifts (t : Trace) : List Drift :=
  ((t.purchases.filter stale).map (Order.drift true)) ++
  ((t.sales.filter stale).map (Order.drift false))

theorem Valid.noDrift {t : Trace} (h : Valid t) : t.drifts = [] := by
  have a : t.purchases.filter stale = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro o ho
    obtain ⟨r, hr, mem⟩ := List.mem_flatMap.mp ho
    simp [stale, ((h.fair r hr).buy.each o mem).1]
  have b : t.sales.filter stale = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro o ho
    obtain ⟨r, hr, mem⟩ := List.mem_flatMap.mp ho
    simp [stale, ((h.fair r hr).sell.each o mem).1]
  simp [Trace.drifts, a, b]

/-- Forget only the epoch and its pricing snapshot. All events, balance
reads, journal beneficiaries and paid amounts remain available. -/
def Trace.unpriced (t : Trace) : Trace :=
  let clear := fun (b : Batch) => { b with orders := b.orders.map fun o =>
    { o with booking := { o.booking with epoch := 0, settledAt := 0, nav := 0, supply := 0 } } }
  { t with rounds := t.rounds.map fun r =>
    { r with subscriptions := clear r.subscriptions, redemptions := clear r.redemptions } }

end AsyncNAV
