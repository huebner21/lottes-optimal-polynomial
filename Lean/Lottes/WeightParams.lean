import Lottes.Optimizer
import Lottes.WeightCore
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Uniform scalar estimates for the Lottes weights -/

noncomputable section
namespace Lottes.Weight
open Real Finset

def h (k : ℕ) := - Real.log (s k)

variable {k : ℕ}

theorem theta_gt (k : ℕ) : 0 < theta k := by unfold theta; positivity

theorem theta_small (hk : 0 < k) : theta k ≤ π / 6 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold theta
  apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
  linarith

theorem w_gt (hk : 0 < k) : 0 < w k :=
  Real.sin_pos_of_pos_of_lt_pi (theta_gt k) (by linarith [theta_small hk, Real.pi_pos])

theorem w_le_half (hk : 0 < k) : w k ≤ 1 / 2 := by
  rw [← Real.sin_pi_div_six]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [theta_gt k, Real.pi_pos])
    (by linarith [Real.pi_pos]) (theta_small hk)

theorem w_lt_angle (k : ℕ) : w k < theta k := Real.sin_lt (theta_gt k)

theorem s_low (hk : 0 < k) : 3 / 4 ≤ s k := by
  unfold s
  nlinarith [w_le_half hk, w_gt hk]

theorem s_gt (hk : 0 < k) : 0 < s k := by linarith [s_low hk]

theorem h_gt (hk : 0 < k) : 0 < h k :=
  neg_pos.mpr (Real.log_neg (s_gt hk) (by unfold s; nlinarith [w_gt hk]))

theorem h_small (hk : 0 < k) : h k ≤ 4 / 3 * theta k ^ 2 := by
  have hs := s_gt hk
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv] at hh
  refine hh.trans ?_
  rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hs]
  have hw : w k ^ 2 ≤ theta k ^ 2 := by nlinarith [w_lt_angle k, w_gt hk]
  have hz := mul_le_mul_of_nonneg_left (s_low hk) (sq_nonneg (theta k))
  unfold s at *
  nlinarith

theorem hK_small (hk : 0 < k) : h k * K k < 1 := by
  have hK : 0 ≤ K k := by unfold K; positivity
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (h_small hk) hK)
  have he : theta k * (2 * (2 * k + 1)) = π := by
    unfold theta; field_simp
  have hh := congrArg (fun x : ℝ => x ^ 2) he
  dsimp at hh
  have hp : π^2 < 12 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  unfold K
  nlinarith [sq_nonneg (theta k)]

theorem wh_sum_small (hk : 0 < k) (j : ℕ) (hj : j ≤ k) :
    w k * h k * (∑ i ∈ range j, d i ^ 2) < 1 := by
  have hsq : ∑ i ∈ range j, d i ^ 2 ≤ ∑ i ∈ range k, d i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun _ _ _ => sq_nonneg _)
  have ht := theta_gt k
  have hw := w_gt hk
  have hh := h_gt hk
  suffices theta k * (4 / 3 * theta k ^ 2) * (∑ i ∈ range k, d i ^ 2) < 1 by
    exact lt_of_le_of_lt (mul_le_mul
      (mul_le_mul (w_lt_angle k).le (h_small hk) hh.le ht.le) hsq
      (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)) this
  rw [sum_d_sq]
  have he : theta k * (2 * (2 * k + 1)) = π := by
    unfold theta; field_simp
  have hp : π^3 < 36 := by
    have := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide : (3:ℕ) ≠ 0)
    linarith
  rw [← he] at hp
  have hk' : 0 ≤ (k : ℝ) := by positivity
  nlinarith only [hp, show 0 ≤ theta k ^ 3 * (12 * (k : ℝ)^2 + 8 * k + 1) by positivity]

end Lottes.Weight
