import Lottes.WeightSweep
import Lottes.WeightGrowth
import Lottes.WeightExpansion
import Lottes.WeightBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # Exact and sharp bounds on the optimal fourth-kind increment weights

The recurrence is given by v_zero and v_succ. The signed, uniform error
bound for all truncations is signed_error in WeightBounds. Here we
identify the resulting weights with the optimizer, prove the strict
inequalities and give the sharp limiting endpoints.
-/
noncomputable section
namespace Lottes.Weight
open Finset Filter Topology Real

variable {k i j : ℕ}

theorem a_sum (hk : 0 < k) : ∑ i ∈ range (k+1), a k i = 1 := by
  have H := optimizer_expansion hk 0
  rw [optimizer_zero hk] at H
  simp only [mul_zero, sub_zero, W_one] at H
  rw [H]
  apply sum_congr rfl
  intro i _
  unfold a; ring

theorem beta_last (hk : 0 < k) :
    beta k k = (2 * (k : ℝ) + 1) * w k * s k ^ k := by
  have H := a_sum hk
  rw [sum_range_succ] at H
  have hb : beta k k = a k k := by rw [beta, ← H, add_sub_cancel_left]
  rw [hb, a, entry_top hk, d]
  ring

theorem beta_last_lt (hk : 0 < k) : beta k k < π / 2 := by
  have hw := w_gt hk
  have hs : s k ^ k ≤ 1 := pow_le_one₀ (s_gt hk).le
    (by unfold s; nlinarith [sq_nonneg (w k)])
  rw [beta_last hk, ← theta_mul k]
  exact (mul_le_of_le_one_right (by positivity) hs).trans_lt
    (mul_lt_mul_of_pos_left (w_lt_angle k) (by positivity))

/-- Theorem 4, strict inequalities within every row. -/
theorem row_bounds (hk : 0 < k) :
    StrictMonoOn (beta k) (Set.Iic k) ∧ beta k 0 = 1 ∧
    beta k k = (2 * (k : ℝ) + 1) * w k * s k ^ k ∧ beta k k < π/2 := by
  exact ⟨fun _ _ _ hj hij => beta_lt hk hij hj, beta_zero k, beta_last hk, beta_last_lt hk⟩

/-- Ordinary fourth-kind normalized residuals. -/
def residual (i : ℕ) (x : ℝ) : ℝ := (W i).eval (1 - 2*x) / d i

theorem telescoping (k j : ℕ) (x : ℝ) :
    (∑ i ∈ range j, a k i * residual i x) + beta k j * residual j x =
    1 - ∑ i ∈ range j, beta k (i+1) * (residual i x - residual (i+1) x) := by
  induction j with
  | zero => simp [beta_zero, residual, W, d]
  | succ j ih =>
    rw [sum_range_succ, sum_range_succ, beta_step]
    linear_combination ih

/-- The increment weights reconstruct the actual scalar optimizer at every x. -/
theorem increment_expansion (hk : 0 < k) (x : ℝ) :
    (optimizer k).eval x =
    1 - ∑ i ∈ range k, beta k (i+1) * (residual i x - residual (i+1) x) := by
  rw [← telescoping, optimizer_expansion hk]
  have hb : beta k k = a k k := by
    have H := a_sum hk
    rw [sum_range_succ] at H
    rw [beta, ← H, add_sub_cancel_left]
  rw [hb, ← sum_range_succ]
  apply sum_congr rfl
  intro i _
  unfold a residual
  have hd := (d_pos i).ne'
  field_simp

theorem theta_zero : Tendsto theta atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ))
    (fun k => by dsimp; linarith [Nat.cast_nonneg (α := ℝ) k])
    tendsto_natCast_atTop_atTop

theorem h_zero : Tendsto h atTop (𝓝 0) := by
  have hw : Tendsto w atTop (𝓝 0) := by
    simpa only [Real.sin_zero] using (Real.continuous_sin.tendsto 0).comp theta_zero
  have hs : Tendsto s atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hw.pow 2)
  simpa only [Real.log_one, neg_zero] using (hs.log one_ne_zero).neg

theorem kh_zero : Tendsto (fun k : ℕ => (k : ℝ) * h k) atTop (𝓝 0) := by
  have hu : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ)) (fun k => by simp)
        tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop 0] with k hk
    exact mul_nonneg (Nat.cast_nonneg _) (h_gt hk).le
  · filter_upwards [eventually_gt_atTop 0] with k hk
    apply (le_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mpr
    have H := hK_small hk
    unfold K at H
    nlinarith

theorem first_limit : Tendsto (fun k => beta k 1) atTop (𝓝 1) := by
  have hw : Tendsto w atTop (𝓝 0) := by
    simpa only [Real.sin_zero] using (Real.continuous_sin.tendsto 0).comp theta_zero
  have hu : Tendsto (fun k => 1 + w k * h k) atTop (𝓝 1) := by
    simpa using (hw.mul h_zero).const_add 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop 0] with k hk using (beta_first hk).1.le
  · filter_upwards [eventually_gt_atTop 0] with k hk using (beta_first hk).2

theorem last_limit : Tendsto (fun k => beta k k) atTop (𝓝 (π / 2)) := by
  have hc : Tendsto (fun k => Real.sinc (theta k)) atTop (𝓝 1) := by
    simpa using (Real.continuous_sinc.tendsto 0).comp theta_zero
  have he : Tendsto (fun k : ℕ => Real.exp (-(k * h k))) atTop (𝓝 1) := by
    have hz := kh_zero.neg
    rw [neg_zero] at hz
    simpa using (Real.continuous_exp.tendsto 0).comp hz
  have hl := (hc.mul he).const_mul (π / 2)
  rw [one_mul, mul_one] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [beta_last hk, Real.sinc_of_ne_zero (theta_gt k).ne', ← theta_mul k,
      ← mul_neg, Real.exp_nat_mul, h, neg_neg, Real.exp_log (s_gt hk), w]
  have ht := (theta_gt k).ne'
  field_simp

theorem beta_log (hk : 0 < k) : log (beta k k) = logMax (2 * (k : ℝ) + 1) := by
  have hm : 3 ≤ 2 * (k : ℝ) + 1 := by
    have hu : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hm' : 0 < 2 * (k : ℝ) + 1 := by positivity
  have hw := w_gt hk
  have hs := s_gt hk
  have ht : t (2 * (k : ℝ) + 1) = theta k := rfl
  rw [beta_last hk, log_mul (mul_pos hm' hw).ne' (pow_pos hs k).ne',
      log_mul hm'.ne' hw.ne', log_pow, s_eq_cos_sq, log_pow, logMax, ht, w]
  push_cast
  ring

/-- Larger target degrees strictly increase the maximum weight. -/
theorem beta_last_strict : StrictMonoOn (fun k : ℕ => beta k k) (Set.Ici 1) := by
  have hp (n : ℕ) (hn : 0 < n) : 0 < beta n n := by
    rw [beta_last hn]
    exact mul_pos (mul_pos (by positivity) (w_gt hn)) (pow_pos (s_gt hn) _)
  have he (n : ℕ) (hn : 1 ≤ n) : (2 * (n : ℝ) + 1) ∈ Set.Ici (3 : ℝ) := by
    have hu : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [Set.mem_Ici]; linarith
  intro i hi j hj hij
  apply (log_lt_log_iff (hp i hi) (hp j hj)).mp
  rw [beta_log hi, beta_log hj]
  apply logMax_increasing (he i hi) (he j hj)
  have ha : (i : ℝ) < j := by exact_mod_cast hij
  linarith

end Lottes.Weight
