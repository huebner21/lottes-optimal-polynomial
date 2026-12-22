import Lottes.WeightSweep
import Mathlib.Tactic.NormNum

/-! # Arithmetic count and a uniform numerical guarantee

Unit-cost real arithmetic with w and h given. Charge two operations for d,
eight per input cell in the backward pass, six in the forward pass, and
three per pass for the scalar. Indexing and allocation are separate. -/
noncomputable section
namespace Lottes.Weight

def costs (per : ℕ) : List Cell → ℕ
  | [] => 0
  | _ :: xs => per + costs per xs

def runCost (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => runCost k r + 3 + costs 8 (run k r)

def rowCost (k r : ℕ) := runCost k r + costs 6 (run k r)

theorem costs_eq (per : ℕ) (xs : List Cell) : costs per xs = per * xs.length := by
  induction xs with
  | nil => simp [costs]
  | cons _ xs ih => simp only [costs,ih,List.length_cons]; ring

theorem runCost_eq (k r : ℕ) : runCost k r = r * (3 + 8*(k+1)) := by
  induction r with
  | zero => simp [runCost]
  | succ r ih => rw [runCost,ih,costs_eq,run_length]; ring

theorem rowCost_bound {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    rowCost k r ≤ 19*k*(r+1) := by
  rw [rowCost, runCost_eq, costs_eq, run_length]
  nlinarith [Nat.mul_le_mul_right r hk]

theorem eighteen {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k) :
    0 ≤ beta k j - approx k j 18 ∧ beta k j - approx k j 18 < 8.23 / (10:ℝ)^18 := by
  have H := signed_error hk hj 18
  norm_num [Nat.factorial] at H
  exact ⟨sub_nonneg.mpr H.1, H.2.trans (by norm_num)⟩

theorem row_eighteen {k : ℕ} (hk : 1 ≤ k) :
    (allWeights k 18).length = k+1 ∧ rowCost k 18 ≤ 361*k ∧
    ∀ j (hj : j ≤ k), 0 ≤ beta k j - (allWeights k 18)[j]'(by rw [allWeights_length]; omega) ∧
      beta k j - (allWeights k 18)[j]'(by rw [allWeights_length]; omega) < 8.23 / (10:ℝ)^18 := by
  refine ⟨allWeights_length _ _, by nlinarith [rowCost_bound hk 18], ?_⟩
  intro j hj
  simpa [allWeights_correct, List.getElem_range'] using eighteen hk hj

end Lottes.Weight
