import Alternation
import Lottes.Optimizer

/-! Exact solution, including uniqueness, on the full contractive class.
We use upper bounds and IsLUB so that a polynomial with an unbounded quotient
is never assigned a spurious finite loss by the real-valued supremum. -/
noncomputable section
open Polynomial Set
namespace Lottes

def admissible (k : ℕ) (p : ℝ[X]) : Prop :=
  p.natDegree ≤ k ∧ p.eval 0 = 1 ∧ ∀ x ∈ Ioc (0:ℝ) 1, |p.eval x| < 1

def quotient (p : ℝ[X]) (x : ℝ) : ℝ :=
  x * p.eval x ^ 2 / (1 - p.eval x ^ 2)

def feasibleCosts (k : ℕ) : Set ℝ :=
  {c | ∃ p, admissible k p ∧ ∀ x ∈ Ioc (0:ℝ) 1, quotient p x ≤ c}

variable {k : ℕ}

theorem optimizer_admissible (hk : 1 ≤ k) : admissible k (optimizer k) := by
  refine ⟨optimizer_degree hk, optimizer_zero hk, ?_⟩
  intro x hx
  have hh := optimizer_bound hk (Set.Ioc_subset_Icc_self hx)
  have he : 0 < s k * x := mul_pos (s_pos hk) hx.1
  have hw : 0 < w k ^ 2 := sq_pos_of_pos (w_pos hk)
  have hsq : (optimizer k).eval x ^ 2 < 1 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ w k ^ 2 + s k * x by positivity)
    linarith
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

lemma den_pos {p : ℝ[X]} (hp : admissible k p) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    0 < 1 - p.eval x ^ 2 := by
  have h := abs_lt.mp (hp.2.2 x hx)
  nlinarith [mul_pos (sub_pos.mpr h.2) (show 0 < 1 + p.eval x by linarith)]

theorem quotient_le_iff (hk : 1 ≤ k) {p : ℝ[X]} (hp : admissible k p)
    {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    quotient p x ≤ w k ^ 2 / s k ↔
      (w k ^ 2 + s k * x) * p.eval x ^ 2 ≤ w k ^ 2 := by
  unfold quotient
  rw [div_le_div_iff₀ (den_pos hp hx) (s_pos hk)]
  constructor <;> intro H <;> linarith

theorem optimizer_max (hk : 1 ≤ k) :
    IsGreatest (quotient (optimizer k) '' Ioc (0:ℝ) 1) (w k ^ 2 / s k) := by
  have hp := optimizer_admissible hk
  constructor
  · have hx : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
    refine ⟨1, hx, ?_⟩
    have H := node_contact hk (Fin.last k)
    rw [node_last hk] at H
    unfold quotient
    rw [div_eq_div_iff (den_pos hp hx).ne' (s_pos hk).ne']
    linarith
  · rintro _ ⟨x,hx,rfl⟩
    exact (quotient_le_iff hk hp hx).mpr (optimizer_bound hk (Ioc_subset_Icc_self hx))

/-- The extra contact at zero comes from the right-hand derivative. -/
theorem derivative_at_zero_le (hk : 1 ≤ k) {p : ℝ[X]} (h0 : p.eval 0 = 1)
    (hb : ∀ x ∈ Ioc (0:ℝ) 1, (w k ^ 2 + s k * x) * p.eval x ^ 2 ≤ w k ^ 2) :
    p.derivative.eval 0 ≤ (optimizer k).derivative.eval 0 := by
  let q : ℝ[X] := (C (w k ^ 2) + C (s k) * X) * p ^ 2 - C (w k ^ 2)
  have hh : q.derivative.eval 0 ≤ 0 := by
    apply Alternation.right_slope
    · simp [q, h0]
    · intro u hu
      simpa [q, sub_nonpos] using hb u hu
  simp [q, derivative_mul, derivative_pow, h0] at hh
  rw [optimizer_derivative hk, le_div_iff₀ (by have := w_pos hk; positivity)]
  linarith

theorem optimizer_unique (hk : 1 ≤ k) {p : ℝ[X]} (hp : admissible k p)
    (hc : ∀ x ∈ Ioc (0:ℝ) 1, quotient p x ≤ w k ^ 2 / s k) :
    p = optimizer k := by
  have hb : ∀ x ∈ Ioc (0:ℝ) 1, (w k ^ 2 + s k * x) * p.eval x ^ 2 ≤ w k ^ 2 :=
    fun x hx => (quotient_le_iff hk hp hx).mp (hc x hx)
  have hv : X ∣ p - optimizer k := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, hp.2.1, optimizer_zero hk, sub_self]
  obtain ⟨d,hd⟩ := hv
  suffices d = 0 by rw [this, mul_zero] at hd; exact sub_eq_zero.mp hd
  by_cases hd0 : d = 0
  · exact hd0
  have hdeg := (natDegree_sub_le p (optimizer k)).trans (max_le hp.1 (optimizer_degree hk))
  rw [hd, natDegree_X_mul hd0] at hdeg
  apply Alternation.unique_increasing (node_strict hk) (show d.natDegree < k by omega)
  intro i
  by_cases hi : i = 0
  · subst i
    have hd' := congrArg (fun q : ℝ[X] => q.derivative.eval 0) hd
    simp [derivative_mul] at hd'
    simp only [Fin.val_zero, pow_zero, one_mul, node_zero hk]
    linarith [derivative_at_zero_le hk hp.2.1 hb]
  have hx : 0 < node k i := by
    rw [← node_zero hk]
    exact node_strict hk (Fin.pos_of_ne_zero hi)
  have hh := hb _ ⟨hx, (node_mem hk i).2⟩
  have hm : 0 < w k ^ 2 + s k * node k i := by
    have := w_pos hk
    have := s_pos hk
    positivity
  have hsq : p.eval (node k i) ^ 2 ≤ (optimizer k).eval (node k i) ^ 2 := by
    apply le_of_mul_le_mul_left _ hm
    exact hh.trans (node_contact hk i).symm.le
  have hj := congrArg (fun q : ℝ[X] => q.eval (node k i)) hd
  simp only [eval_sub, eval_mul, eval_X] at hj
  apply nonpos_of_mul_nonpos_right _ hx
  rw [← mul_assoc, mul_comm _ ((-1 : ℝ)^i.val), mul_assoc, ← hj]
  rcases neg_one_pow_eq_or ℝ i.val with hn|hn <;>
    have hsign := node_sign hk i <;> rw [hn] at hsign ⊢ <;> nlinarith

/-- Theorem 1. The minimum over all real upper bounds, the attained
supremum for the optimizer, and the uniqueness assertion. -/
theorem theorem_one (hk : 1 ≤ k) :
    IsLeast (feasibleCosts k) (Real.tan (theta k) ^ 2) ∧
    IsGreatest (quotient (optimizer k) '' Ioc (0:ℝ) 1) (Real.tan (theta k) ^ 2) ∧
    ∀ p : ℝ[X], admissible k p →
      ((∀ x ∈ Ioc (0:ℝ) 1, quotient p x ≤ Real.tan (theta k) ^ 2) ↔ p = optimizer k) := by
  rw [← w_div_s_tan hk]
  have hg := optimizer_max hk
  have hh : ∀ x ∈ Ioc (0:ℝ) 1, quotient (optimizer k) x ≤ w k ^ 2 / s k :=
    fun x hx => hg.2 (mem_image_of_mem _ hx)
  refine ⟨⟨⟨optimizer k, optimizer_admissible hk, hh⟩, ?_⟩, hg, ?_⟩
  · rintro c ⟨p,hp,hc⟩
    by_contra! h
    have he := optimizer_unique hk hp (fun x hx => (hc x hx).trans h.le)
    subst p
    obtain ⟨x, hx, hxe⟩ := hg.1
    exact h.not_ge (hxe ▸ hc x hx)
  · intro p hp
    exact ⟨optimizer_unique hk hp, fun he => he.symm ▸ hh⟩

end Lottes
