import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Monotonicity of the largest increment weight across degrees -/
noncomputable section
namespace Lottes.Weight
open Real

/-- The continuous angle as a function of m = 2k + 1. -/
def t (m : ℝ) := π / (2 * m)

def logMax (m : ℝ) := log m + log (sin (t m)) + (m - 1) * log (cos (t m))

theorem t_bounds {m : ℝ} (hm : 3 ≤ m) :
    0 < t m ∧ t m < π / 2 ∧ 1/2 ≤ cos (t m) := by
  have hm' : 0 < m := by linarith
  have hp : 0 < t m := by unfold t; positivity
  have h3 : t m ≤ π / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  refine ⟨hp, by linarith [Real.pi_pos], ?_⟩
  rw [← cos_pi_div_three]
  exact cos_le_cos_of_nonneg_of_le_pi hp.le (by linarith [pi_pos]) h3

/-- A weaker logarithmic estimate than the integral bound suffices for m ≥ 3. -/
theorem log_term_ge {x : ℝ} (hx : 0 < x) (hu : x < π / 2) (hc : 1/2 ≤ cos x) :
    0 ≤ log (cos x) + (2/3) * (x * sin x / cos x) := by
  have hs := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  have hc' : 0 < cos x := by linarith
  have hb : 1 - cos x ≤ 2/3 * (x * sin x) := by
    have hu' := Real.sin_lt hx
    have hz := Real.cos_sq_add_sin_sq x
    nlinarith only [hz, mul_le_mul_of_nonneg_left (Real.cos_le_one x) (sub_nonneg.mpr hc),
      mul_lt_mul_of_pos_right hu' hs]
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hc')
  rw [log_inv] at hl
  have hh : (cos x)⁻¹ - 1 ≤ 2/3 * (x * sin x / cos x) := by
    rw [inv_eq_one_div, ← mul_div_assoc, sub_le_iff_le_add]
    all_goals field_simp
    all_goals linarith
  linarith

theorem logMax_increasing : StrictMonoOn logMax (Set.Ici 3) := by
  have hd : ∀ m : ℝ, 3 ≤ m → ∃ d : ℝ, 0 < d ∧ HasDerivAt logMax d m := by
    intro m hm
    have hm' : 0 < m := by linarith
    obtain ⟨hp, hu, hc⟩ := t_bounds hm
    have hs := sin_pos_of_pos_of_lt_pi hp (by linarith [pi_pos])
    have hc' : 0 < cos (t m) := by linarith
    have ht : HasDerivAt t (-(t m) / m) m := by
      have H := (hasDerivAt_const m π).div ((hasDerivAt_id' m).const_mul 2)
        (by change 2 * m ≠ 0; positivity)
      unfold t
      convert H using 1
      dsimp
      field_simp
      ring
    have H := (((hasDerivAt_id' m).log hm'.ne').add (ht.sin.log hs.ne')).add
      (((hasDerivAt_id' m).sub_const 1).mul (ht.cos.log hc'.ne'))
    refine ⟨_, ?_, H⟩
    have h1 : 0 < (1 - t m * cos (t m) / sin (t m)) / m := by
      apply div_pos _ hm'
      apply sub_pos.mpr
      rw [div_lt_iff₀ hs, one_mul]
      have htan := lt_tan hp hu
      rwa [tan_eq_sin_div_cos, lt_div_iff₀ hc'] at htan
    have h2 : 0 ≤ log (cos (t m)) + ((m-1)/m) * (t m * sin (t m) / cos (t m)) := by
      apply le_trans (log_term_ge hp hu hc)
      have hr : (2 : ℝ)/3 ≤ (m-1)/m := (le_div_iff₀ hm').mpr (by linarith)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hr (by positivity))
    convert add_pos_of_pos_of_nonneg h1 h2 using 1
    ring
  apply strictMonoOn_of_deriv_pos (convex_Ici 3)
  · intro m hm
    obtain ⟨d, _, hh⟩ := hd m hm
    exact hh.continuousAt.continuousWithinAt
  · intro m hm
    obtain ⟨d, hp, hh⟩ := hd m (interior_subset hm)
    rwa [hh.deriv]

end Lottes.Weight
