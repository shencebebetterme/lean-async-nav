import AsyncNAV.Model

namespace AsyncNAV

/-- Consecutive closes with no gap in the epoch counters, no change of
custodian and no overlapping request windows. -/
inductive Ledger (v : Venue) (cutoff : Nat) (goal : Balances) : Cursor → List Round → Prop where
  | finish {p} (time : p.atBlock = cutoff) (final : p.balances = goal) :
      Ledger v cutoff goal p []
  | step {p r rs} (localOK : r.OK v p cutoff) (rest : Ledger v cutoff goal r.next rs) :
      Ledger v cutoff goal p (r :: rs)

theorem scan_iff {v cutoff goal p rs} :
    scan v cutoff goal p rs = true ↔ Ledger v cutoff goal p rs := by
  induction rs generalizing p with
  | nil =>
    rw [scan, decide_eq_true_eq]
    constructor
    · exact fun h => .finish h.1 h.2
    · intro h
      cases h with | finish a b => exact ⟨a, b⟩
  | cons r rs ih =>
    rw [scan, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · exact fun h => .step h.1 h.2
    · intro h
      cases h with | step a b => exact ⟨a, b⟩

/-- The beneficiary, valuation and paid quantity in the journal agree
with both ends of the on-chain movement, down to the maximal integer
output affordable at the frozen rate. -/
def Order.Entitled (o : Order) (m : Mark) (f : Terms) : Prop :=
  o.booking.epoch = o.epoch ∧ o.epoch = f.epoch ∧
  o.booking.settledAt = m.settledAt ∧ o.booking.nav = f.nav ∧
  o.booking.supply = f.supply ∧ o.booking.beneficiary = o.controller ∧
  o.claim.transfer.destination = o.controller ∧ o.booking.paid = o.claim.transfer.amount ∧
  o.requestedAt < m.atBlock ∧ m.settledAt < o.claim.atBlock ∧
  f.rate.ExactFloor o.escrow.amount o.claim.transfer.amount

theorem Order.entitled {o : Order} {v p m cutoff f}
    (h : o.OK v p m cutoff f) (hd : 0 < f.rate.den) (ht : m.settledAt ≤ cutoff) :
    o.Entitled m f := by
  rcases h with ⟨⟨_, early, _, _, _, _, epoch, _, escrow, _⟩,
                 ⟨late, _, _, _, _, _, transfer⟩, quote, paid, booking⟩
  unfold Entitled
  rw [booking, transfer, escrow]
  refine ⟨epoch.symm, epoch, rfl, rfl, rfl, rfl, rfl, rfl, early, Nat.lt_of_le_of_lt ht late, ?_⟩
  change f.rate.ExactFloor o.quantity o.claim.paid
  rw [paid, quote]
  exact f.rate.exact hd _

structure Batch.Allocated (b : Batch) (m : Mark) (f : Terms) (reserve : Nat) : Prop where
  each : ∀ o ∈ b.orders, o.Entitled m f
  funded : b.paid ≤ reserve
  dust : reserve + 1 ≤ b.paid + b.orders.length

theorem Batch.allocated {b : Batch} {v p m cutoff f input output}
    (h : b.OK v p m cutoff f input output) (hd : 0 < f.rate.den) (ht : m.settledAt ≤ cutoff) :
    b.Allocated m f output := by
  rcases h with ⟨hne, _, hin, hout, all⟩
  have every : ∀ o ∈ b.orders, o.OK v p m cutoff f := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using all
  have paid : b.paid = ((b.orders.map Order.quantity).map f.rate.quote).sum := by
    unfold Batch.paid
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro o ho
    obtain ⟨hquote, hpaid, _⟩ := (every o ho).2.2
    exact hpaid.trans hquote
  have gap := f.rate.dust hd (b.orders.map Order.quantity) (by simpa using hne)
  rw [List.length_map] at gap
  rw [hout, hin]
  refine ⟨fun o ho => Order.entitled (every o ho) hd ht, ?_, ?_⟩
  · rw [paid]
    exact gap.1
  · rw [paid]
    exact gap.2

structure Round.Fair (r : Round) (v : Venue) : Prop where
  valued : r.mark.position.ExactFloor r.mark.units r.mark.preview
  buy : r.subscriptions.Allocated r.mark (r.buy v) (sharesReserved r)
  sell : r.redemptions.Allocated r.mark (r.sell v) (cashReserved r)

theorem Round.fair {r : Round} {v p cutoff} (h : r.OK v p cutoff) : r.Fair v := by
  obtain ⟨⟨_, _, _, ht, _, _, _, _, _, preview, _⟩, _, _, sub, red⟩ := h
  refine ⟨?_, Batch.allocated sub (Nat.zero_lt_succ _) ht, Batch.allocated red ?_ ht⟩
  · rw [preview]
    exact r.mark.position.exact (Nat.zero_lt_succ _) _
  · change 0 < r.subscriptions.supplyAfter + virtualShares
    exact Nat.add_pos_right _ (by decide : 0 < virtualShares)

theorem Ledger.fair {v cutoff goal p rs} (h : Ledger v cutoff goal p rs) :
    ∀ r ∈ rs, r.Fair v := by
  induction h with
  | finish => simp
  | step localOK _ ih =>
    exact List.forall_mem_cons.mpr ⟨Round.fair localOK, ih⟩

/-- Reconcile both reserve accounts, supply, custody and signed external
revaluations through an arbitrary number of consecutive closes. -/
structure Accrued (p goal : Balances) (rs : List Round) : Prop where
  cash : p.cash + total cashIn rs = goal.cash + total cashReserved rs
  shares : p.supply + total sharesReserved rs = goal.supply + total sharesIn rs
  heldCash : p.heldCash + total cashReserved rs = goal.heldCash
  heldShares : p.heldShares + total sharesReserved rs = goal.heldShares
  assets : (p.assets : Int) + revaluation p.assets rs + total cashIn rs =
    (goal.assets : Int) + total cashReserved rs

theorem Ledger.accrued {v cutoff goal p rs} (h : Ledger v cutoff goal p rs) :
    Accrued p.balances goal rs := by
  induction h with
  | finish _ final =>
    rw [final]
    constructor <;> simp [total, revaluation]
  | @step p r rs ok _ ih =>
    obtain ⟨⟨_, _, _, _, _, _, _, supply, _⟩,
          ⟨_, _, navIn, mint, navOut, burn, _⟩,
          ⟨cash, assets, shares, heldCash, heldShares, _⟩, _⟩ := ok
    rcases ih with ⟨c, s, hc, hs, nav⟩
    simp only [total, Round.next] at c s hc hs nav
    constructor <;>
      simp only [total, revaluation, List.map_cons, List.sum_cons] <;> omega

theorem Ledger.bounds {v cutoff goal p rs} (h : Ledger v cutoff goal p rs) :
    total cashReserved rs + rs.length ≤ total cashPaid rs + total redeemers rs ∧
    total sharesReserved rs + rs.length ≤ total sharesPaid rs + total subscribers rs := by
  induction h with
  | finish => simp [total]
  | @step p r rs ok _ ih =>
    have a : cashReserved r + 1 ≤ cashPaid r + redeemers r := (Round.fair ok).sell.dust
    have b : sharesReserved r + 1 ≤ sharesPaid r + subscribers r := (Round.fair ok).buy.dust
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem Round.backed {r : Round} {v p cutoff} (h : r.OK v p cutoff) : r.next.Backed := by
  obtain ⟨⟨_, _, _, _, _, _, cash, _, _, preview, proposal, applied, _⟩,
          ⟨_, _, navIn, _, navOut, _⟩, ⟨post, assets, _⟩, _⟩ := h
  change r.post.assets = r.post.cash + r.mark.position.quote r.mark.units
  omega

theorem Ledger.backed {v cutoff goal p rs} (h : Ledger v cutoff goal p rs) (start : p.Backed) :
    goal.assets = goal.cash + (closingPosition p.position rs).value := by
  induction h with
  | finish _ final =>
    rw [← final, closingPosition]
    exact start
  | step ok _ ih =>
    exact ih (Round.backed ok)

end AsyncNAV
