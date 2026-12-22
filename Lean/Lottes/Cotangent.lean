import Lottes.Optimizer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
The scalar estimate in Lottes's Conjecture 3.5. We prove it by differentiating
a trigonometric inequality twice on (0, π/2), the range needed here.
-/

noncomputable section

open Real Set
namespace Lottes

private theorem positive_of_positive_derivative {f g : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (h0 : f 0 = 0) (hd : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Ioo (0 : ℝ) x, 0 < g t) : 0 < f x := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g hx hc.continuousOn (fun t _ => hd t)
  rw [h0, sub_zero, sub_zero] at he
  exact (div_pos_iff_of_pos_right hx).mp (he ▸ hg t ht)

private def gap (x : ℝ) : ℝ :=
  3 * x ^ 2 - (3 + x ^ 2) * sin x ^ 2

private def slopeGap (x : ℝ) : ℝ :=
  6 * x - 2 * x * sin x ^ 2 - 2 * (3 + x ^ 2) * (sin x * cos x)

private def curvatureGap (x : ℝ) : ℝ :=
  2 * ((sin x - x * cos x) * (5 * sin x + x * cos x) + x ^ 2 * sin x ^ 2)

private theorem hasDerivAt_gap (x : ℝ) : HasDerivAt gap (slopeGap x) x := by
  have dx := (hasDerivAt_id' x).fun_pow 2
  have ds := (Real.hasDerivAt_sin x).fun_pow 2
  refine ((dx.const_mul 3).fun_sub ((dx.const_add 3).fun_mul ds)).congr_deriv ?_
  unfold slopeGap
  norm_num
  ring

private theorem hasDerivAt_slopeGap (x : ℝ) : HasDerivAt slopeGap (curvatureGap x) x := by
  have dx := hasDerivAt_id' x
  have ds := Real.hasDerivAt_sin x
  have a := (dx.const_mul 6).fun_sub ((dx.const_mul 2).fun_mul (ds.fun_pow 2))
  have b := (((dx.fun_pow 2).const_add 3).const_mul 2).fun_mul
    (ds.fun_mul (Real.hasDerivAt_cos x))
  refine (a.fun_sub b).congr_deriv ?_
  unfold curvatureGap
  norm_num
  linarith only [Real.sin_sq_add_cos_sq x]

private theorem curvatureGap_pos {x : ℝ} (hx : 0 < x) (hu : x < π / 2) :
    0 < curvatureGap x := by
  have hc : 0 < cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu⟩
  have hs : 0 < sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have ht := Real.lt_tan hx hu
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
  have hp := sub_pos.mpr ht
  unfold curvatureGap
  positivity

theorem cotangent_inequality {x : ℝ} (hx : 0 < x) (hu : x < π / 2) :
    1 / x ^ 2 - 2 / 3 < (1 - sin x ^ 2) / sin x ^ 2 := by
  have hs : 0 < sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have hf : 0 < gap x := by
    refine positive_of_positive_derivative hx (by simp [gap]) hasDerivAt_gap ?_
    intro t ht
    refine positive_of_positive_derivative ht.1 (by simp [slopeGap]) hasDerivAt_slopeGap ?_
    intro z hz
    exact curvatureGap_pos hz.1 (hz.2.trans (ht.2.trans hu))
  unfold gap at hf
  field_simp
  linarith only [hf]

theorem cotangent_lower {k : ℕ} (hk : 1 ≤ k) :
    4 * (2 * (k : ℝ) + 1) ^ 2 / π ^ 2 - 2 / 3 < s k / w k ^ 2 := by
  have h : 1 / theta k ^ 2 = 4 * (2 * (k : ℝ) + 1) ^ 2 / π ^ 2 := by
    unfold theta
    rw [div_pow, div_div_eq_mul_div]
    ring
  rw [← h]
  exact cotangent_inequality (theta_pos k) (theta_lt hk)

theorem conjectured_denominator_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < 4 * (2 * (k : ℝ) + 1) ^ 2 / π ^ 2 - 2 / 3 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : π ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ pi_pos.le pi_le_four 2
  have hn : (3 : ℝ) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  rw [sub_pos, lt_div_iff₀ (pow_pos pi_pos 2)]
  linarith only [hn, hp]

/-- Comparison of the levelwise scalar factors in Lemma 3.2 and equation (18).
No assertion about a particular multigrid hierarchy is needed for this implication. -/
theorem conjectured_factor {k : ℕ} (hk : 1 ≤ k) {C : ℝ} (hC : 0 < C) :
    C / (C + (Real.tan (theta k) ^ 2)⁻¹) <
      C / (C + (4 * (2 * (k : ℝ) + 1) ^ 2 / π ^ 2 - 2 / 3)) := by
  rw [← w_div_s_tan hk, inv_div]
  exact div_lt_div_of_pos_left hC (add_pos hC (conjectured_denominator_pos hk))
    (by linarith only [cotangent_lower hk])

end Lottes

