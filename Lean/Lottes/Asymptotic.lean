import Lottes.Optimizer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Asymptotics.Defs

/-! # The next term in the optimized inverse loss

Bounding cos(2x) between its degree-six and degree-eight Taylor polynomials
gives a one-sided remainder estimate on 0 < x ≤ 1 and hence for all k ≥ 1.
-/

noncomputable section

open Real Asymptotics Filter Set
namespace Lottes

private theorem from_derivative {f : ℝ → ℝ} (hf : f 0 = 0)
    (hd : ∀ t : ℝ, 0 ≤ t → ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  have hm : MonotoneOn f (Ici (0:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t ht
      obtain ⟨_, h, _⟩ := hd t ht
      exact h.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_, h, _⟩ := hd t (interior_subset ht)
      exact h.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_, h, hs⟩ := hd t (interior_subset ht)
      exact hs.trans_eq h.deriv.symm
  exact fun x hx => hf.symm.trans_le (hm (mem_Ici.mpr le_rfl) hx hx)

private theorem cosine_taylor {x : ℝ} (hx : 0 ≤ x) :
    1 - x^2/2 + x^4/24 - x^6/720 ≤ cos x ∧
    cos x ≤ 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 := by
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ cos t - 1 + t^2/2 := by
    apply from_derivative (f := fun t => cos t - 1 + t^2/2) (by simp)
    intro t ht
    refine ⟨_, ((hasDerivAt_cos t).sub_const 1).add (((hasDerivAt_id' t).pow 2).div_const 2), ?_⟩
    norm_num
    linarith [Real.sin_le ht]
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ sin t - t + t^3/6 := by
    apply from_derivative (f := fun t => sin t - t + t^3/6) (by simp)
    intro t ht
    have d := hasDerivAt_id' t
    refine ⟨_, ((hasDerivAt_sin t).sub d).add ((d.pow 3).div_const 6), ?_⟩
    norm_num
    linarith [h2 t ht]
  have h4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ 1 - cos t - t^2/2 + t^4/24 := by
    apply from_derivative (f := fun t => 1 - cos t - t^2/2 + t^4/24) (by simp)
    intro t ht
    have d := hasDerivAt_id' t
    refine ⟨_, (((hasDerivAt_cos t).const_sub 1).sub ((d.pow 2).div_const 2)).add
      ((d.pow 4).div_const 24), ?_⟩
    norm_num
    linarith [h3 t ht]
  have h5 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - sin t - t^3/6 + t^5/120 := by
    apply from_derivative (f := fun t => t - sin t - t^3/6 + t^5/120) (by simp)
    intro t ht
    have d := hasDerivAt_id' t
    refine ⟨_, ((d.sub (hasDerivAt_sin t)).sub ((d.pow 3).div_const 6)).add
      ((d.pow 5).div_const 120), ?_⟩
    norm_num
    linarith [h4 t ht]
  have h6 : ∀ t : ℝ, 0 ≤ t → 0 ≤ cos t - 1 + t^2/2 - t^4/24 + t^6/720 := by
    apply from_derivative (f := fun t => cos t - 1 + t^2/2 - t^4/24 + t^6/720) (by simp)
    intro t ht
    have d := hasDerivAt_id' t
    refine ⟨_, ((((hasDerivAt_cos t).sub_const 1).add ((d.pow 2).div_const 2)).sub
      ((d.pow 4).div_const 24)).add ((d.pow 6).div_const 720), ?_⟩
    norm_num
    linarith [h5 t ht]
  have h7 : ∀ t : ℝ, 0 ≤ t → 0 ≤ sin t - t + t^3/6 - t^5/120 + t^7/5040 := by
    apply from_derivative (f := fun t => sin t - t + t^3/6 - t^5/120 + t^7/5040) (by simp)
    intro t ht
    have d := hasDerivAt_id' t
    refine ⟨_, ((((hasDerivAt_sin t).sub d).add ((d.pow 3).div_const 6)).sub
      ((d.pow 5).div_const 120)).add ((d.pow 7).div_const 5040), ?_⟩
    norm_num
    linarith [h6 t ht]
  have h8 : ∀ t : ℝ, 0 ≤ t → 0 ≤ 1 - cos t - t^2/2 + t^4/24 - t^6/720 + t^8/40320 := by
    apply from_derivative
      (f := fun t => 1 - cos t - t^2/2 + t^4/24 - t^6/720 + t^8/40320) (by simp)
    intro t ht
    have d := hasDerivAt_id' t
    refine ⟨_, (((((hasDerivAt_cos t).const_sub 1).sub ((d.pow 2).div_const 2)).add
      ((d.pow 4).div_const 24)).sub ((d.pow 6).div_const 720)).add
      ((d.pow 8).div_const 40320), ?_⟩
    norm_num
    linarith [h7 t ht]
  constructor <;> linarith only [h6 x hx, h8 x hx]

private theorem weighted_sine_sq {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    0 < x^2 - (1 + x^2/3 + x^4/15) * sin x ^ 2 ∧
    x^2 - (1 + x^2/3 + x^4/15) * sin x ^ 2 ≤ x^8/90 := by
  obtain ⟨ha,hb⟩ := cosine_taylor (show 0 ≤ 2*x by positivity)
  rw [cos_two_mul_eq_one_sub] at ha hb
  have h8 : 0 < x^8 := by positivity
  have h10 : x^10 ≤ x^8 := pow_le_pow_of_le_one hx.le hu (by decide)
  have h12 : x^12 ≤ x^10 := pow_le_pow_of_le_one hx.le hu (by decide)
  have hd : 0 ≤ 1 + x^2/3 + x^4/15 := by positivity
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha hd, h8, h10]
  · linarith only [mul_le_mul_of_nonneg_left hb hd, h8, h12, pow_pos hx 10]

theorem cotangent_remainder {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    0 < (1 - sin x ^ 2) / sin x ^ 2 - (1 / x^2 - 2/3 + x^2/15) ∧
    (1 - sin x ^ 2) / sin x ^ 2 - (1 / x^2 - 2/3 + x^2/15) ≤ 2/45 * x^4 := by
  have h3 : x^3 ≤ x := by
    simpa using pow_le_pow_of_le_one hx.le hu (show 1 ≤ 3 by decide)
  have hs : x/2 ≤ sin x := by linarith [Real.sin_gt_sub_cube hx hu]
  have hp : 0 < sin x := by linarith
  have he : (1 - sin x ^ 2) / sin x ^ 2 - (1 / x^2 - 2/3 + x^2/15) =
      (x^2 - (1 + x^2/3 + x^4/15) * sin x ^ 2) / (x^2 * sin x ^ 2) := by
    field_simp
    ring
  obtain ⟨hl,hh⟩ := weighted_sine_sq hx hu
  rw [he]
  refine ⟨div_pos hl (by positivity), (div_le_iff₀ (by positivity)).mpr ?_⟩
  have hsq := pow_le_pow_left₀ (by positivity) hs 2
  linarith only [hh, mul_le_mul_of_nonneg_left hsq (pow_nonneg hx.le 6)]

/-- The three terms of the inverse-loss expansion in Lottes, Section 3.2. -/
def inverseLossExpansion (k : ℕ) : ℝ :=
  4 * (2 * (k : ℝ) + 1)^2 / π^2 - 2/3 + π^2 / (60 * (2 * (k : ℝ) + 1)^2)

theorem inverse_loss_remainder {k : ℕ} (hk : 1 ≤ k) :
    0 < (tan (theta k)^2)⁻¹ - inverseLossExpansion k ∧
    (tan (theta k)^2)⁻¹ - inverseLossExpansion k ≤ 2/45 * (1 / (k : ℝ)^4) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by linarith
  have ht : theta k ≤ 1 / (k : ℝ) := by
    unfold theta
    rw [div_le_div_iff₀ (by positivity) hp]
    linarith [mul_le_mul_of_nonneg_right pi_le_four hp.le]
  have hu : theta k ≤ 1 := ht.trans ((div_le_iff₀ hp).mpr (by linarith))
  have hg : inverseLossExpansion k = 1 / theta k ^ 2 - 2/3 + theta k ^ 2 / 15 := by
    unfold inverseLossExpansion theta
    have := Real.pi_pos
    field_simp
    ring
  obtain ⟨hl,hh⟩ := cotangent_remainder (theta_pos k) hu
  rw [← w_div_s_tan hk, inv_div, hg]
  refine ⟨hl, hh.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [div_pow, one_pow] using pow_le_pow_left₀ (theta_pos k).le ht 4

/-- Remainder of order k⁻⁴ as k tends to infinity. -/
theorem inverse_loss_asymptotic :
    (fun k : ℕ => (tan (theta k)^2)⁻¹ - inverseLossExpansion k)
      =O[atTop] (fun k : ℕ => 1 / (k : ℝ)^4) := by
  refine isBigO_iff.mpr ⟨2/45, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  obtain ⟨hl,hu⟩ := inverse_loss_remainder hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl, abs_of_nonneg (by positivity)]
  exact hu

end Lottes
