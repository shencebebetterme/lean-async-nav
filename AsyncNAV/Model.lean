import AsyncNAV.Rate

/-!
Ledger for a closed asynchronous window. One six-decimal asset, one 18-decimal
vault share, a par-decimal ERC-4626 sleeve and a single cash custodian. Both
sides settle in every round. Everyone claims only after the last round.
-/
namespace AsyncNAV

structure Venue where
  asset : Nat
  vault : Nat
  sleeve : Nat
  safe : Nat
  silo : Nat
  valuer : Nat
deriving DecidableEq

/-- Cash belongs to the custodian. Held balances are unclaimed reserves on
the vault. The silo holds requests until settlement. -/
structure Balances where
  cash : Nat
  supply : Nat
  assets : Nat
  heldCash : Nat
  heldShares : Nat
  siloCash : Nat
  siloShares : Nat
deriving DecidableEq

structure Position where
  units : Nat
  issued : Nat
  backing : Nat
deriving DecidableEq

def Position.value (a : Position) : Nat :=
  Rate.quote ⟨a.backing + 1, a.issued + 1⟩ a.units

structure Cursor where
  atBlock : Nat
  balances : Balances
  depositEpoch : Nat
  redeemEpoch : Nat
  position : Position
deriving DecidableEq

abbrev Cursor.Backed (p : Cursor) :=
  p.balances.assets = p.balances.cash + p.position.value

structure Transfer where
  token : Nat
  source : Nat
  destination : Nat
  amount : Nat
deriving DecidableEq

/-- Position readback, valuation proposal and actual update. -/
structure Mark where
  atBlock : Nat
  cash : Nat
  supply : Nat
  units : Nat
  issued : Nat
  backing : Nat
  preview : Nat
  proposedAt : Nat
  settledAt : Nat
  valuer : Nat
  settler : Nat
  proposed : Nat
  applied : Nat
  movement : Transfer
deriving DecidableEq

structure Status where
  pending : Nat
  claimable : Nat
deriving DecidableEq

structure Claim where
  atBlock : Nat
  sender : Nat
  controller : Nat
  receiver : Nat
  spent : Nat
  paid : Nat
  transfer : Transfer
deriving DecidableEq

/-- The fund accountant's journal. In particular, a receipt alone has no
epoch field in the Deposit or Withdraw event. -/
structure Booking where
  epoch : Nat
  settledAt : Nat
  nav : Nat
  supply : Nat
  beneficiary : Nat
  paid : Nat
deriving DecidableEq

structure Order where
  requestedAt : Nat
  owner : Nat
  controller : Nat
  sender : Nat
  epoch : Nat
  quantity : Nat
  escrow : Transfer
  locked : Status
  ready : Status
  quote : Nat
  claim : Claim
  done : Status
  booking : Booking
deriving DecidableEq

structure Batch where
  epoch : Nat
  settlement : Nat
  navAfter : Nat
  supplyAfter : Nat
  assets : Nat
  shares : Nat
  cashFlow : Transfer
  shareFlow : Transfer
  orders : List Order
deriving DecidableEq

structure Round where
  mark : Mark
  subscriptions : Batch
  redemptions : Batch
  post : Balances
deriving DecidableEq

structure Trace where
  venue : Venue
  opening : Cursor
  rounds : List Round
  cutoff : Nat
  closing : Balances
deriving DecidableEq

def Venue.actors (v : Venue) := [v.asset, v.vault, v.sleeve, v.safe, v.silo, v.valuer]

def Mark.position (m : Mark) : Rate := ⟨m.backing + 1, m.issued + 1⟩

/-- Claim pricing uses the pre-batch state at the original strike. -/
structure Terms where
  epoch : Nat
  nav : Nat
  supply : Nat
  input : Nat
  output : Nat
  rate : Rate

def virtualShares : Nat := 10 ^ 12

def Round.buy (v : Venue) (r : Round) : Terms :=
  ⟨r.subscriptions.epoch, r.mark.applied, r.mark.supply, v.asset, v.vault,
    ⟨r.mark.supply + virtualShares, r.mark.applied + 1⟩⟩

/-- The vault executes subscriptions first. Redemptions see the supply
and net assets just after those subscriptions. -/
def Round.sell (v : Venue) (r : Round) : Terms :=
  ⟨r.redemptions.epoch, r.subscriptions.navAfter, r.subscriptions.supplyAfter,
    v.vault, v.asset, ⟨r.subscriptions.navAfter + 1, r.subscriptions.supplyAfter + virtualShares⟩⟩

def Mark.holdings (m : Mark) : Position := ⟨m.units, m.issued, m.backing⟩

def Round.next (r : Round) : Cursor :=
  ⟨r.mark.settledAt, r.post, r.subscriptions.epoch + 2, r.redemptions.epoch + 2, r.mark.holdings⟩

def closingPosition (p : Position) : List Round → Position
  | [] => p
  | r :: rs => closingPosition r.mark.holdings rs

def Trace.endValue (t : Trace) : Nat := (closingPosition t.opening.position t.rounds).value

def Order.paid (o : Order) := o.claim.paid
def Batch.paid (b : Batch) := (b.orders.map Order.paid).sum

def total (f : Round → Nat) (rs : List Round) := (rs.map f).sum
def cashIn (r : Round) := r.subscriptions.assets
def sharesIn (r : Round) := r.redemptions.shares
def cashReserved (r : Round) := r.redemptions.assets
def sharesReserved (r : Round) := r.subscriptions.shares
def cashPaid (r : Round) := r.redemptions.paid
def sharesPaid (r : Round) := r.subscriptions.paid
def redeemers (r : Round) := r.redemptions.orders.length
def subscribers (r : Round) := r.subscriptions.orders.length

/-- Signed external NAV changes, stripping out every intervening movement. -/
def revaluation (last : Nat) : List Round → Int
  | [] => 0
  | r :: rs => (r.mark.applied : Int) - last + revaluation r.post.assets rs

def Trace.beforeClaims (t : Trace) : Balances :=
  { t.closing with
    heldCash := t.closing.heldCash + total cashPaid t.rounds
    heldShares := t.closing.heldShares + total sharesPaid t.rounds }

def Trace.purchases (t : Trace) := t.rounds.flatMap fun r => r.subscriptions.orders
def Trace.sales (t : Trace) := t.rounds.flatMap fun r => r.redemptions.orders
def Trace.orders (t : Trace) := t.purchases ++ t.sales

abbrev address (x : Nat) := 0 < x ∧ x < 2 ^ 160

abbrev Trace.Header (t : Trace) : Prop :=
  t.venue.actors.Nodup ∧ t.venue.actors.all (fun x => decide (address x)) = true ∧
  t.rounds ≠ [] ∧ t.opening.depositEpoch % 2 = 1 ∧
  0 < t.opening.redeemEpoch ∧ t.opening.redeemEpoch % 2 = 0 ∧
  t.opening.balances.heldCash = 0 ∧ t.opening.balances.heldShares = 0 ∧
  t.opening.balances.siloCash = 0 ∧ t.opening.balances.siloShares = 0 ∧
  (t.purchases.map Order.controller).Nodup ∧ (t.sales.map Order.controller).Nodup ∧
  (t.orders.map Order.requestedAt).Nodup ∧ (t.orders.map (fun o => o.claim.atBlock)).Nodup ∧
  t.opening.position.units ≤ t.opening.position.issued ∧ t.opening.Backed

abbrev Order.Request (o : Order) (v : Venue) (p : Cursor) (m : Mark) (f : Terms) : Prop :=
  p.atBlock < o.requestedAt ∧ o.requestedAt < m.atBlock ∧
  address o.controller ∧ o.controller ∉ v.actors ∧
  o.owner = o.controller ∧ o.sender = o.controller ∧
  o.epoch = f.epoch ∧ 0 < o.quantity ∧
  o.escrow = ⟨f.input, o.controller, v.silo, o.quantity⟩ ∧
  o.locked = ⟨o.quantity, 0⟩ ∧ o.ready = ⟨0, o.quantity⟩ ∧ o.done = ⟨0, 0⟩

abbrev Order.Delivery (o : Order) (v : Venue) (cutoff : Nat) (f : Terms) : Prop :=
  cutoff < o.claim.atBlock ∧ o.claim.sender = o.controller ∧
  o.claim.controller = o.controller ∧ o.claim.receiver = o.controller ∧
  o.claim.spent = o.quantity ∧ 0 < o.claim.paid ∧
  o.claim.transfer = ⟨f.output, v.vault, o.controller, o.claim.paid⟩

abbrev Order.Priced (o : Order) (m : Mark) (f : Terms) : Prop :=
  o.quote = f.rate.quote o.quantity ∧ o.claim.paid = o.quote ∧
  o.booking = ⟨f.epoch, m.settledAt, f.nav, f.supply, o.controller, o.claim.paid⟩

abbrev Order.OK (o : Order) (v : Venue) (p : Cursor) (m : Mark) (cutoff : Nat) (f : Terms) : Prop :=
  o.Request v p m f ∧ o.Delivery v cutoff f ∧ o.Priced m f

abbrev Batch.OK (b : Batch) (v : Venue) (p : Cursor) (m : Mark)
    (cutoff : Nat) (f : Terms) (input output : Nat) : Prop :=
  b.orders ≠ [] ∧ b.epoch = b.settlement ∧
  input = (b.orders.map Order.quantity).sum ∧ output = f.rate.quote input ∧
  b.orders.all (fun o => decide (o.OK v p m cutoff f)) = true

/-- Fixed sleeve units and supply throughout the window. A direct gain
or a simulator burn changes the backing of the same investment contract. -/
abbrev Mark.Carry (m : Mark) (v : Venue) (p : Cursor) : Prop :=
  m.units = p.position.units ∧ m.issued = p.position.issued ∧
  m.movement.token = v.asset ∧
  ((address m.movement.source ∧ m.movement.source ∉ v.actors ∧
    m.movement.destination = v.sleeve ∧ m.backing = p.position.backing + m.movement.amount) ∨
   (m.movement.source = v.sleeve ∧ m.movement.destination = 0 ∧
    m.backing + m.movement.amount = p.position.backing))

abbrev Mark.OK (m : Mark) (v : Venue) (p : Cursor) (cutoff : Nat) : Prop :=
  p.atBlock < m.atBlock ∧ m.atBlock < m.proposedAt ∧
  m.proposedAt < m.settledAt ∧ m.settledAt ≤ cutoff ∧
  m.valuer = v.valuer ∧ m.settler = v.safe ∧
  m.cash = p.balances.cash ∧ m.supply = p.balances.supply ∧
  m.units ≤ m.issued ∧ m.preview = m.position.quote m.units ∧
  m.proposed = m.cash + m.preview ∧ m.applied = m.proposed ∧ m.Carry v p

abbrev Round.Settled (r : Round) (v : Venue) (p : Cursor) : Prop :=
  r.subscriptions.epoch = p.depositEpoch ∧ r.redemptions.epoch = p.redeemEpoch ∧
  r.subscriptions.navAfter = r.mark.applied + cashIn r ∧
  r.subscriptions.supplyAfter = r.mark.supply + sharesReserved r ∧
  r.redemptions.navAfter + cashReserved r = r.subscriptions.navAfter ∧
  r.redemptions.supplyAfter + sharesIn r = r.subscriptions.supplyAfter ∧
  r.subscriptions.cashFlow = ⟨v.asset, v.silo, v.safe, cashIn r⟩ ∧
  r.subscriptions.shareFlow = ⟨v.vault, 0, v.vault, sharesReserved r⟩ ∧
  r.redemptions.cashFlow = ⟨v.asset, v.safe, v.vault, cashReserved r⟩ ∧
  r.redemptions.shareFlow = ⟨v.vault, v.silo, 0, sharesIn r⟩

abbrev Round.Balanced (r : Round) (p : Cursor) : Prop :=
  r.post.cash + cashReserved r = p.balances.cash + cashIn r ∧
  r.post.assets = r.redemptions.navAfter ∧ r.post.supply = r.redemptions.supplyAfter ∧
  r.post.heldCash = p.balances.heldCash + cashReserved r ∧
  r.post.heldShares = p.balances.heldShares + sharesReserved r ∧
  r.post.siloCash = 0 ∧ r.post.siloShares = 0

abbrev Round.OK (r : Round) (v : Venue) (p : Cursor) (cutoff : Nat) : Prop :=
  r.mark.OK v p cutoff ∧ r.Settled v p ∧ r.Balanced p ∧
  r.subscriptions.OK v p r.mark cutoff (r.buy v) (cashIn r) (sharesReserved r) ∧
  r.redemptions.OK v p r.mark cutoff (r.sell v) (sharesIn r) (cashReserved r)

/-- The recursive cursor carries the previous balances, next epochs and
lower time bound. The terminal target backs out the delayed claim payments. -/
def scan (v : Venue) (cutoff : Nat) (goal : Balances) (p : Cursor) : List Round → Bool
  | [] => decide (p.atBlock = cutoff ∧ p.balances = goal)
  | r :: rs => decide (r.OK v p cutoff) && scan v cutoff goal r.next rs

def check (t : Trace) : Bool :=
  decide t.Header && scan t.venue t.cutoff t.beforeClaims t.opening t.rounds

end AsyncNAV
