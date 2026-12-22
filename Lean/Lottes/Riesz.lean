import Lottes.RieszSeparation
import Lottes.Optimality

/-! # The second proof by Riesz separation

The global bound follows by moving a maximizer to zero and applying separation
to the nearby sine zero. Rigidity then recovers the shifted Chebyshev polynomial.
The uniqueness argument here does not use optimizer_unique or its slope bound.
-/

noncomputable section

open Real Polynomial Set
namespace Lottes.Riesz

variable {k : ℕ} {p : ℝ[X]}

/-- The odd trigonometric polynomial used for the second proof. -/
def A (k : ℕ) (p : ℝ[X]) (t : ℝ) : ℝ :=
  (sin t / w k) * p.eval ((sin t ^ 2 - w k ^ 2) / s k)

theorem trig_A (hp : p.natDegree ≤ k) : Trig (2*k+1) (A k p) := by
  have hh : Trig 2 (fun t => (sin t ^ 2 - w k ^ 2) / s k) := by
    have hu := ((trig_sin.pow 2).sub (Trig.const _ (w k ^ 2))).scale (s k)⁻¹
    simpa only [one_mul, inv_mul_eq_div] using hu
  have hv : Trig 1 (fun t => sin t / w k) := by
    simpa only [inv_mul_eq_div] using trig_sin.scale (w k)⁻¹
  rw [Nat.add_comm]
  exact hv.mul (hh.poly hp)

theorem A_zero (k : ℕ) (p : ℝ[X]) (z : ℤ) : A k p (z * π) = 0 := by
  simp [A, sin_int_mul_pi]

theorem A_theta (hk : 1 ≤ k) (hp : p.eval 0 = 1) : A k p (theta k) = 1 := by
  unfold A
  change w k / w k * p.eval ((w k ^ 2 - w k ^ 2) / s k) = 1
  rw [div_self (w_pos hk).ne', sub_self, zero_div, hp, one_mul]

theorem A_outer (hk : 1 ≤ k) (hp : admissible k p)
    (hc : ∀ x ∈ Ioc (0 : ℝ) 1, quotient p x ≤ w k ^ 2 / s k)
    {t : ℝ} (ht : w k ≤ |sin t|) : |A k p t| ≤ 1 := by
  let x := (sin t ^ 2 - w k ^ 2) / s k
  have hs := s_pos hk
  have hw := w_pos hk
  have hv : w k ^ 2 + s k * x = sin t ^ 2 := by
    unfold x
    rw [mul_div_cancel₀ _ hs.ne']
    ring
  have h0 : 0 ≤ x := by
    apply div_nonneg _ hs.le
    apply sub_nonneg.mpr
    simpa only [sq_abs] using pow_le_pow_left₀ hw.le ht 2
  have h1 : x ≤ 1 := by
    apply (div_le_one hs).mpr
    unfold s
    linarith [sin_sq_le_one t]
  have hq : (w k ^ 2 + s k * x) * p.eval x ^ 2 ≤ w k ^ 2 := by
    rcases h0.eq_or_lt with he|he
    · simp [← he, hp.2.1]
    exact (quotient_le_iff hk hp ⟨he,h1⟩).mp (hc _ ⟨he,h1⟩)
  rw [hv] at hq
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs, A, mul_pow, div_pow, one_pow, div_mul_eq_mul_div, div_le_one (pow_pos hw 2)]
  exact hq

private theorem global_max (k : ℕ) (p : ℝ[X]) :
    ∃ r ∈ Icc (0 : ℝ) (π/2), ∀ t, |A k p t| ≤ |A k p r| := by
  have hc : Continuous (A k p) := by
    have hp : Continuous (fun x => p.eval x) :=
      continuous_iff_continuousAt.mpr fun x => (p.hasDerivAt x).continuousAt
    exact (continuous_sin.div_const _).mul
      (hp.comp (((continuous_sin.pow 2).sub continuous_const).div_const _))
  obtain ⟨r, hr, hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0:ℝ) ≤ π/2 by positivity)) hc.abs.continuousOn
  refine ⟨r,hr,?_⟩
  intro t
  have h := hm (show arcsin |sin t| ∈ Icc (0 : ℝ) (π/2) from
    ⟨arcsin_nonneg.mpr (abs_nonneg _), arcsin_le_pi_div_two _⟩)
  have he : |A k p (arcsin |sin t|)| = |A k p t| := by
    simp only [A, sin_arcsin (show -1 ≤ |sin t| by linarith [abs_nonneg (sin t)])
      (abs_sin_le_one _), sq_abs, abs_mul, abs_div, abs_abs]
  exact he.symm.trans_le h

private theorem frequency (k : ℕ) :
    ((2*k+1 : ℕ) : ℝ) * theta k = π/2 := by
  push_cast
  exact theta_mul k

theorem A_bound (hk : 1 ≤ k) (hp : admissible k p)
    (hc : ∀ x ∈ Ioc (0 : ℝ) 1, quotient p x ≤ w k ^ 2 / s k) (t : ℝ) :
    |A k p t| ≤ 1 := by
  obtain ⟨r, hr, hm⟩ := global_max k p
  apply (hm t).trans
  by_contra! h
  have hz : A k p 0 = 0 := by simp [A]
  have hr' : 0 < r := hr.1.lt_of_ne (by intro he; rw [← he, hz, abs_zero] at h; linarith)
  let f := fun y => A k p r * A k p (r+y)
  have hf : Trig (2*k+1) f := ((trig_A hp.1).shift r).scale _
  have hf0 : f 0 = |A k p r| ^ 2 := by simp [f, sq]
  have hm' : ∀ t, |f t| ≤ f 0 := by
    intro y
    rw [hf0, sq]
    exact (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hm (r+y)) (abs_nonneg _))
  have hs := separation (by omega) (theta_pos k) (frequency k) hr' hf hm'
    (by rw [hf0]; exact pow_pos (by linarith) 2) (by simp [f, hz])
  have ht : w k ≤ |sin r| :=
    (sin_le_sin_of_le_of_le_pi_div_two (by linarith [theta_pos k, pi_pos]) hr.2 hs).trans
      (le_abs_self _)
  exact h.not_ge (A_outer hk hp hc ht)

/-- The maximum at theta is exactly at the sharp separation distance. -/
theorem A_rigid (hk : 1 ≤ k) (hp : admissible k p)
    (hc : ∀ x ∈ Ioc (0 : ℝ) 1, quotient p x ≤ w k ^ 2 / s k)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (π/2)) :
    A k p t = sin ((2*(k : ℝ)+1) * t) := by
  let f := fun y => A k p (theta k + y)
  have hf := (trig_A hp.1).shift (theta k)
  have hm : f 0 = 1 := by simpa [f] using A_theta hk hp.2.1
  have hc' (y : ℝ) : |f y| ≤ f 0 := by
    rw [hm]
    exact A_bound hk hp hc _
  have hz : f (-theta k) = 0 := by simp [f, A]
  have h := rigidity (by omega) (theta_pos k) (frequency k)
    (theta_pos k) le_rfl hf hc' hz (t - theta k)
    ⟨by linarith [ht.1], by linarith [ht.2, theta_pos k]⟩
  change f (t - theta k) = f 0 * _ at h
  rw [hm, one_mul, mul_sub, frequency, cos_sub_pi_div_two] at h
  unfold f at h
  rw [show theta k + (t - theta k) = t by ring] at h
  push_cast at h
  exact h

theorem A_optimizer (hk : 1 ≤ k) (t : ℝ) :
    A k (optimizer k) t = sin ((2*(k : ℝ)+1) * t) := by
  have he : w k ^ 2 + s k * ((sin t ^ 2 - w k ^ 2) / s k) = sin t ^ 2 := by
    rw [mul_div_cancel₀ _ (s_pos hk).ne']
    ring
  rw [A, div_mul_eq_mul_div, optimizer_sin k he, mul_div_cancel_left₀ _ (w_pos hk).ne']

/-- The trigonometric identity gives equality at k+1 distinct arguments,
which already determines the original polynomial. -/
theorem from_separation (hk : 1 ≤ k) (hp : admissible k p)
    (hc : ∀ x ∈ Ioc (0 : ℝ) 1, quotient p x ≤ w k ^ 2 / s k) :
    p = optimizer k := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (node_strict hk).injective
  · intro i
    have hi := A_rigid hk hp hc (t := contactAngle k i)
      ⟨(contactAngle_pos i).le, contactAngle_le i⟩
    have hv := hi.trans (A_optimizer hk (contactAngle k i)).symm
    exact mul_left_cancel₀ (div_pos (contactAngle_sin_pos i) (w_pos hk)).ne' hv
  · rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (max_le hp.1 (optimizer_degree hk))

/-- The identity on all of ℝ, including the zeros of sine. -/
theorem A_identity (hk : 1 ≤ k) (hp : admissible k p)
    (hc : ∀ x ∈ Ioc (0 : ℝ) 1, quotient p x ≤ w k ^ 2 / s k) (t : ℝ) :
    A k p t = sin ((2*(k : ℝ)+1) * t) := by
  rw [from_separation hk hp hc]
  exact A_optimizer hk t

/-- An independent route from Riesz separation to the conclusion of Theorem 1. -/
theorem theorem_one (hk : 1 ≤ k) :
    IsLeast (feasibleCosts k) (tan (theta k) ^ 2) ∧
    IsGreatest (quotient (optimizer k) '' Ioc (0:ℝ) 1) (tan (theta k) ^ 2) ∧
    ∀ q : ℝ[X], admissible k q →
      ((∀ x ∈ Ioc (0:ℝ) 1, quotient q x ≤ tan (theta k) ^ 2) ↔ q = optimizer k) := by
  rw [← w_div_s_tan hk]
  have hg := optimizer_max hk
  have hh : ∀ x ∈ Ioc (0:ℝ) 1, quotient (optimizer k) x ≤ w k ^ 2 / s k :=
    fun x hx => hg.2 (mem_image_of_mem _ hx)
  refine ⟨⟨⟨optimizer k, optimizer_admissible hk, hh⟩, ?_⟩, hg, ?_⟩
  · rintro c ⟨q,hq,hc⟩
    by_contra! h
    have he := from_separation hk hq (fun x hx => (hc x hx).trans h.le)
    subst q
    obtain ⟨x, hx, hxe⟩ := hg.1
    exact h.not_ge (hxe ▸ hc x hx)
  · intro q hq
    exact ⟨from_separation hk hq, fun he => he.symm ▸ hh⟩

end Lottes.Riesz
