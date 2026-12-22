import Lottes.Dissipation

/-! A recursive V-cycle proof in energy coordinates. The Galerkin prolongation
P is an isometry from the coarse energy space to the fine one. P† is restriction.
A half-cycle H below goes fine to coarse, so H† is the half called E by Lottes. -/
noncomputable section
namespace Lottes
open Polynomial
open scoped RealInnerProductSpace
open ContinuousLinearMap (adjoint)
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Fine-to-coarse error after smoothing and an inexact Galerkin solve. -/
def down (T : Module.End ℝ E) (P : F →L[ℝ] E) (k : ℕ) (H : F →L[ℝ] F) :
    E →L[ℝ] E :=
  let G := LinearMap.toContinuousLinearMap (aeval T (optimizer k))
  G - P.comp ((ContinuousLinearMap.id ℝ F - H).comp ((adjoint P).comp G))

/-- The approximation inequality in the energy metric, for every fine vector. -/
structure Level (T : Module.End ℝ E) (P : F →L[ℝ] E) (C : ℝ) : Prop where
  symmetric : T.IsSymmetric
  spec : ∀ t : ℝ, T.HasEigenvalue t → t ∈ Set.Ioc (0 : ℝ) 1
  positive : ∀ y, 0 ≤ ⟪T y, y⟫
  isometry : ∀ z, ‖P z‖ = ‖z‖
  constant : 0 ≤ C
  approx : ∀ y, ‖y - P (adjoint P y)‖^2 ≤ C * ⟪T y, y⟫

def factor (C : ℝ) (k : ℕ) := C / (C + (Real.tan (theta k)^2)⁻¹)

theorem factor_mem {k : ℕ} (hk : 1 ≤ k) {C : ℝ} (hc : 0 ≤ C) :
    factor C k ∈ Set.Ico (0:ℝ) 1 := by
  have hw := w_pos hk
  have hs := s_pos hk
  rw [factor, ← w_div_s_tan hk, inv_div]
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [show 0 < s k / w k ^ 2 by positivity])⟩

private theorem combine {D C q X Y Z W : ℝ} (hd : 0 < D) (hc : 0 ≤ C)
    (hq : C / (C+D) ≤ q) (h1 : q ≤ 1) (hw : 0 ≤ W)
    (hdiss : D*W ≤ X-Y) (hap : Y-Z ≤ C*W) :
    Y-Z + q*Z ≤ q*X := by
  have hq' := (div_le_iff₀ (by positivity : 0 < C+D)).mp hq
  have hq0 : 0 ≤ q := le_trans (by positivity) hq
  have hh : D*(Y-Z) ≤ C*(X-Y) := by
    linarith only [mul_le_mul_of_nonneg_left hdiss hc, mul_le_mul_of_nonneg_left hap hd.le]
  have hxy : 0 ≤ X-Y := (mul_nonneg hd.le hw).trans hdiss
  apply le_of_mul_le_mul_left _ hd
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h1),
    mul_le_mul_of_nonneg_right hq' hxy]

theorem step_bound {T : Module.End ℝ E} {P : F →L[ℝ] E} {C q : ℝ}
    (h : Level T P C) {k : ℕ} (hk : 1 ≤ k) {H : F →L[ℝ] F}
    (hq : factor C k ≤ q) (h1 : q ≤ 1)
    (ih : ∀ z, ‖H z‖^2 ≤ q * ‖z‖^2) (x : E) :
    ‖down T P k H x‖^2 ≤ q * ‖x‖^2 := by
  let y := aeval T (optimizer k) x
  let z := adjoint P y
  have he (v : F) : ‖y - P v‖^2 = ‖y‖^2 - ‖z‖^2 + ‖z - v‖^2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, h.isometry,
      ← ContinuousLinearMap.adjoint_inner_left]
    dsimp [z]
    ring
  have hsplit : ‖y - P z‖^2 = ‖y‖^2 - ‖z‖^2 := by simpa using he z
  have hap := h.approx y
  change ‖y - P z‖^2 ≤ _ at hap
  rw [hsplit] at hap
  have hh := spectral_dissipation hk h.symmetric h.spec x
  change s k / w k ^ 2 * ⟪T y,y⟫ ≤ ‖x‖^2 - ‖y‖^2 at hh
  rw [factor, ← w_div_s_tan hk, inv_div] at hq
  have hd := div_pos (s_pos hk) (sq_pos_of_pos (w_pos hk))
  have hcon := combine hd h.constant hq h1 (h.positive y) hh hap
  change ‖y - P (z - H z)‖^2 ≤ _
  rw [he, sub_sub_cancel]
  exact (add_le_add_right (ih z) _).trans hcon

/-- A hierarchy with an exact solve at its coarsest level, indexed by
its actual half-cycle and by the maximum of the levelwise bounds. -/
inductive Half : ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V], (V →L[ℝ] V) → ℝ → Prop where
  | exactSolve {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Half (0 : E →L[ℝ] E) 0
  | step {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      {T : Module.End ℝ E} {P : F →L[ℝ] E} {C : ℝ} {k : ℕ}
      {H : F →L[ℝ] F} {q : ℝ}
      (h : Level T P C) (hk : 1 ≤ k) (rec : Half H q) :
      Half (down T P k H) (max (factor C k) q)

theorem half_bound {H : E →L[ℝ] E} {q : ℝ} (h : Half H q) :
    q ∈ Set.Ico (0:ℝ) 1 ∧ ∀ x, ‖H x‖^2 ≤ q * ‖x‖^2 := by
  induction h with
  | exactSolve => simp
  | @step _ _ _ _ _ _ _ _ T P C k H q h hk _ ih =>
    have hf := factor_mem hk h.constant
    have hu := max_lt hf.2 ih.1.2
    refine ⟨⟨hf.1.trans (le_max_left _ _),hu⟩, ?_⟩
    exact step_bound h hk (le_max_left _ _) hu.le
      (fun z => (ih.2 z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

/-- Corollary 2 in arbitrary finite dimension. The index q in Half is
the recursively computed maximum, with no hierarchy theorem assumed. -/
theorem symmetric_vcycle {H : E →L[ℝ] E} {q : ℝ} (h : Half H q) :
    ‖(adjoint H).comp H‖ = ‖H‖^2 ∧ ‖H‖^2 ≤ q ∧ q < 1 := by
  obtain ⟨hq,hx⟩ := half_bound h
  have hn : ‖H‖ ≤ Real.sqrt q := by
    refine H.opNorm_le_bound (Real.sqrt_nonneg q) (fun x => ?_)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hq.1]
    exact hx x
  exact ⟨by rw [ContinuousLinearMap.norm_adjoint_comp_self, sq],
    (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (Real.sq_sqrt hq.1), hq.2⟩

end Lottes
