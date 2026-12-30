import Std

/-!
Integer conversions. The gap between flooring a batch and summing individual
floors is bounded by the number of nonempty orders minus one.
-/
namespace AsyncNAV

structure Rate where
  num : Nat
  den : Nat
deriving DecidableEq

namespace Rate

def quote (r : Rate) (x : Nat) : Nat := x * r.num / r.den

/-- Characterization independent of division. All quantities are base units. -/
def ExactFloor (r : Rate) (x paid : Nat) : Prop :=
  paid * r.den ≤ x * r.num ∧ x * r.num < (paid + 1) * r.den

theorem exact (r : Rate) (hd : 0 < r.den) (x : Nat) : r.ExactFloor x (r.quote x) := by
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  rw [Nat.mul_comm (r.quote x + 1)]
  exact Nat.lt_mul_div_succ _ hd

theorem unique (r : Rate) (hd : 0 < r.den) (x paid : Nat)
    (h : r.ExactFloor x paid) : paid = r.quote x := by
  have a : paid ≤ r.quote x := (Nat.le_div_iff_mul_le hd).mpr h.1
  have b : r.quote x < paid + 1 := (Nat.div_lt_iff_lt_mul hd).mpr h.2
  omega

theorem split (r : Rate) (hd : 0 < r.den) (x y : Nat) :
    r.quote x + r.quote y ≤ r.quote (x + y) ∧
    r.quote (x + y) ≤ r.quote x + r.quote y + 1 := by
  obtain ⟨lx, ux⟩ := r.exact hd x
  obtain ⟨ly, uy⟩ := r.exact hd y
  constructor
  · apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add lx ly
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [Nat.add_mul]
    have eq : (r.quote x + r.quote y + 1).succ = (r.quote x + 1) + (r.quote y + 1) := by omega
    rw [eq, Nat.add_mul]
    exact Nat.add_lt_add ux uy

/-- No over-allocation, and at most one lost output unit for each extra
claim. The inputs, conversion factor and number of claims are arbitrary. -/
theorem dust (r : Rate) (hd : 0 < r.den) (xs : List Nat) (hne : xs ≠ []) :
    (xs.map r.quote).sum ≤ r.quote xs.sum ∧
    r.quote xs.sum + 1 ≤ (xs.map r.quote).sum + xs.length := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have tail := ih (by simp)
      have step := r.split hd x (y :: ys).sum
      simp only [List.map_cons, List.sum_cons, List.length_cons] at tail step ⊢
      omega

end Rate
end AsyncNAV
