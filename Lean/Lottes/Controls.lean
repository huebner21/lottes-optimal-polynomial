import Lottes.Weights

/-! # Exact checks of the first two optimizer polynomials and increment rows -/

noncomputable section

open Real Polynomial
namespace Lottes

theorem w_one : w 1 = 1/2 := by
  rw [w, show theta 1 = π/6 by norm_num [theta], sin_pi_div_six]

theorem w_two_sq : w 2 ^ 2 = (3 - √5)/8 := by
  have hh := cos_two_mul_eq_one_sub (theta 2)
  rw [show 2 * theta 2 = π/5 by norm_num [theta]; ring, cos_pi_div_five] at hh
  unfold w
  linarith

theorem w_two : w 2 = (√5 - 1)/4 := by
  have hs : (1:ℝ) ≤ √5 := by
    have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
    nlinarith [sqrt_nonneg 5]
  apply (sq_eq_sq₀ (w_pos (show 1 ≤ 2 by decide)).le (by linarith)).mp
  rw [w_two_sq]
  linarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem s_two : s 2 = (5 + √5)/8 := by
  rw [s, w_two_sq]
  ring

theorem optimizer_one_eval (x : ℝ) :
    (optimizer 1).eval x = 1 - 3/2 * x := by
  simp only [optimizer_eval, s, w_one, W, eval_add, eval_one, eval_mul, eval_X, eval_ofNat]
  ring

theorem optimizer_two_eval (x : ℝ) :
    (optimizer 2).eval x = 1 - (5/2 + √5) * x + 5/4 * (1 + √5) * x^2 := by
  rw [optimizer_eval, w_two_sq, s_two, w_two]
  simp only [W, eval_add, eval_sub, eval_one, eval_mul, eval_X, eval_ofNat]
  have hs : (√5:ℝ)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hc : (√5:ℝ)^3 = 5 * √5 := by rw [pow_succ, hs]
  ring_nf
  rw [hs, hc]
  ring

theorem loss_one : tan (theta 1) ^ 2 = 1 / 3 := by
  rw [← w_div_s_tan (show 1 ≤ 1 by decide), s, w_one]
  norm_num

theorem loss_two : tan (theta 2) ^ 2 = 1 - 2 / √5 := by
  rw [← w_div_s_tan (show 1 ≤ 2 by decide), s_two, w_two_sq]
  have hs : (√5:ℝ)^2 = 5 := Real.sq_sqrt (by norm_num)
  field_simp
  linarith

namespace Weight

theorem beta_one : beta 1 1 = 9/8 := by
  rw [beta_last (show 0 < 1 by decide), s, w_one]
  norm_num

theorem beta_two :
    beta 2 1 = (35-√5)/32 ∧ beta 2 2 = 25 * (1+√5)/64 := by
  have hs : (√5:ℝ)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hc : (√5:ℝ)^3 = 5 * √5 := by rw [pow_succ, hs]
  have h2 : beta 2 2 = 25 * (1+√5)/64 := by
    rw [beta_last (show 0 < 2 by decide), s_two, w_two]
    ring_nf
    rw [hs, hc]
    ring
  refine ⟨?_, h2⟩
  have h := increment_expansion (show 0 < 2 by decide) 1
  rw [optimizer_two_eval] at h
  norm_num [Finset.sum_range_succ, residual, W, d, h2] at h
  linarith

end Weight
end Lottes
