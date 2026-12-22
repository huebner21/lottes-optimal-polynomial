import Lottes.WeightBasis
import Lottes.WeightSeries

/-! # Exact expansion of the affine fourth-kind optimizer -/
noncomputable section
namespace Lottes.Weight
open Finset Polynomial

variable {k i : ℕ}

theorem dual_col (k n r : ℕ) :
    (∑ i ∈ range (k+1), col k r i * (P i).coeff n) =
    (n : ℝ)^r * (P k).coeff n := by
  induction r with
  | zero =>
    simp [col, ite_mul, sum_ite_eq']
  | succ r ih =>
    rw [col, applyM_dual, ih, pow_succ']; ring

/-- Each monomial is multiplied by the correct power of the scale. -/
theorem dual_entry (hk : 0 < k) (n : ℕ) :
    (∑ i ∈ range (k+1), entry k i * (P i).coeff n) =
    s k ^ n * (P k).coeff n := by
  have H := NormedSpace.expSeries_div_hasSum_exp ((n:ℝ) * (-h k))
  rw [← Real.exp_eq_exp_ℝ, Real.exp_nat_mul, h, neg_neg, Real.exp_log (s_gt hk)] at H
  have left : HasSum (fun r => ∑ i ∈ range (k+1), v k r i * (P i).coeff n)
      (∑ i ∈ range (k+1), entry k i * (P i).coeff n) := by
    exact hasSum_sum (f := fun i r => v k r i * (P i).coeff n)
      (fun i hi => (v_hasSum hk (Nat.le_of_lt_succ (mem_range.mp hi))).mul_right _)
  apply left.unique
  apply (H.mul_right ((P k).coeff n)).congr_fun
  intro r
  simp only [v, mul_assoc]
  rw [← mul_sum, dual_col, mul_pow, h, neg_neg]
  ring

theorem P_low (hi : i ≤ k) : (P i).natDegree < k+1 := by
  apply Nat.lt_succ_of_le
  have H : (X - 1 : ℝ[X]).natDegree ≤ 1 := by
    simpa using (natDegree_X_sub_C_le (1 : ℝ))
  exact natDegree_comp_le.trans (by
    calc
      _ ≤ i * 1 := Nat.mul_le_mul (W_degree i) H
      _ ≤ k := by simpa using hi)

/-- Exponentiating the triangular generator acts by substitution. -/
theorem expansion (hk : 0 < k) (x : ℝ) :
    (∑ i ∈ range (k+1), entry k i * (P i).eval x) =
    (P k).eval (s k * x) := by
  have hh (i : ℕ) (hi : i ∈ range (k+1)) :
      entry k i * (P i).eval x =
        ∑ n ∈ range (k+1), entry k i * (P i).coeff n * x^n := by
    rw [eval_eq_sum_range' (P_low (Nat.le_of_lt_succ (mem_range.mp hi))), mul_sum]
    exact sum_congr rfl fun n _ => (mul_assoc _ _ _).symm
  rw [sum_congr rfl hh, sum_comm, eval_eq_sum_range' (P_low (le_refl k))]
  apply sum_congr rfl
  intro n _
  rw [← sum_mul, dual_entry hk, mul_pow]; ring

theorem optimizer_expansion (hk : 0 < k) (x : ℝ) :
    (optimizer k).eval x =
      ∑ i ∈ range (k+1), w k * entry k i * (W i).eval (1 - 2*x) := by
  have H := expansion hk (2 - 2*x)
  simp only [P, eval_comp, eval_sub, eval_X, eval_one] at H
  rw [show 2 - 2*x - 1 = 1 - 2*x by ring,
      show s k * (2 - 2*x) - 1 = 1 - 2 * (w k ^ 2 + s k * x) by unfold s; ring] at H
  rw [optimizer_eval, ← H, mul_sum]
  exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

theorem W_one (i : ℕ) : (W i).eval 1 = d i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [W, d]
  | one => norm_num [W, d]
  | more n h0 h1 =>
    rw [W, eval_sub, eval_mul, h1, h0]
    simp [d]; ring

end Lottes.Weight
