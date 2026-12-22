import Lottes.RieszTrig
import Alternation

/-! # Riesz separation and its equality case

Normalize the positive maximum to occur at angular displacement zero. A zero
at displacement −r with 0 < r ≤ π/(2m) forces equality with the cosine.
The choice of tangent chart places the excluded point between the last
comparison extremum and the specified zero.
-/

noncomputable section

open Real Polynomial Set
namespace Lottes.Riesz

variable {m : ℕ} {a r : ℝ} {f : ℝ → ℝ}

private def chart (a : ℝ) : ℝ := π - 3*a/2
private def coord (a h : ℝ) : ℝ := tan ((h - chart a)/2)
private def window (a : ℝ) : Set ℝ := Ioo (chart a - π) (chart a + π)

private theorem coord_mem {h : ℝ} (hh : h ∈ window a) :
    (h - chart a)/2 ∈ Ioo (-(π/2)) (π/2) := by
  constructor <;> linarith [hh.1, hh.2]

private theorem angle_coord {h : ℝ} (hh : h ∈ window a) : angle (chart a) (coord a h) = h := by
  rw [angle, coord, arctan_tan (coord_mem hh).1 (coord_mem hh).2]
  ring

private theorem coord_strict (a : ℝ) : StrictMonoOn (coord a) (window a) := by
  intro x hx y hy hxy
  exact strictMonoOn_tan (coord_mem hx) (coord_mem hy) (by linarith)

private abbrev Index (m : ℕ) := Fin ((2*m - 1) + 1)

private def grid (a r : ℝ) (i : Index m) : ℝ :=
  if i.val = 0 then -r else 2 * (i.val : ℝ) * a

private theorem grid_mem (hm : 0 < m) (ha : 0 < a) (he : (m : ℝ) * a = π / 2)
    (hr : 0 < r) (hu : r ≤ a) (i : Index m) : grid a r i ∈ window a := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ha' := mul_le_mul_of_nonneg_right hm' ha.le
  have hi : (i.val : ℝ) + 1 ≤ 2 * (m : ℝ) := by
    exact_mod_cast (show i.val + 1 ≤ 2*m by have := i.isLt; omega)
  have hlo : (0 : ℝ) ≤ i.val * a := by positivity
  have hhi := mul_le_mul_of_nonneg_right hi ha.le
  unfold window chart grid
  split <;> constructor <;> linarith [pi_pos]

private theorem grid_strict (m : ℕ) (ha : 0 < a) (hr : 0 < r) :
    StrictMono (grid (m := m) a r) := by
  intro i j hij
  have hn : j.val ≠ 0 := by have : i.val < j.val := hij; omega
  have h : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
  unfold grid
  rw [if_neg hn]
  split
  · exact lt_of_lt_of_le (neg_lt_zero.mpr hr) (by positivity)
  · exact mul_lt_mul_of_pos_right (by linarith) ha

private theorem grid_ne_zero (ha : 0 < a) (hr : 0 < r) (i : Index m) : grid a r i ≠ 0 := by
  unfold grid
  split
  · exact neg_ne_zero.mpr hr.ne'
  · positivity

private theorem grid_sign (_ha : 0 < a) (he : (m : ℝ) * a = π / 2)
    (hr : 0 < r) (hu : r ≤ a) (hf : ∀ t, |f t| ≤ f 0) (hz : f (-r) = 0) (i : Index m) :
    (-1 : ℝ)^i.val * (f (grid a r i) - f 0 * cos (m * grid a r i)) ≤ 0 := by
  by_cases hi : i.val = 0
  · have hc : 0 ≤ cos ((m : ℝ) * r) := by
      apply cos_nonneg_of_neg_pi_div_two_le_of_le
      · exact le_trans (by linarith [pi_pos]) (show 0 ≤ (m : ℝ) * r by positivity)
      · exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans_eq he
    have hf0 := (abs_nonneg _).trans (hf 0)
    rw [grid, if_pos hi, hz, mul_neg, cos_neg, hi, pow_zero, one_mul]
    exact sub_nonpos.mpr (mul_nonneg hf0 hc)
  · have hi' : (m : ℝ) * grid a r i = i.val * π := by
      rw [grid, if_neg hi]
      linarith only [congrArg (fun y : ℝ => 2 * i.val * y) he]
    rw [hi', cos_nat_mul_pi]
    have hb := abs_le.mp (hf (grid a r i))
    rcases neg_one_pow_eq_or ℝ i.val with h|h <;> rw [h] <;> linarith

private theorem split_double_root {P : ℝ[X]} {c : ℝ}
    (h0 : P.eval c = 0) (hd : P.derivative.eval c = 0) :
    ∃ Q : ℝ[X], P = (X-C c)^2 * Q := by
  obtain ⟨R,hr⟩ := (dvd_iff_isRoot.mpr h0 : X - C c ∣ P)
  rw [hr, derivative_mul, derivative_X_sub_C, eval_add, eval_mul, eval_mul, eval_sub,
    eval_X, eval_C, sub_self, zero_mul, add_zero, eval_one, one_mul] at hd
  obtain ⟨Q,hq⟩ := (dvd_iff_isRoot.mpr hd : X - C c ∣ R)
  exact ⟨Q, by rw [hr, hq, sq, mul_assoc]⟩

private theorem polynomial_identity {P : ℝ[X]} {c : ℝ} {x : Index m → ℝ}
    (hp : P.natDegree ≤ 2*m) (h0 : P.eval c = 0) (hd : P.derivative.eval c = 0)
    (hx : StrictMono x) (hxc : ∀ i, x i ≠ c)
    (hs : ∀ i, (-1 : ℝ)^i.val * P.eval (x i) ≤ 0) : P = 0 := by
  obtain ⟨Q,hq⟩ := split_double_root h0 hd
  suffices Q = 0 by rw [hq, this, mul_zero]
  by_cases hz : Q = 0
  · exact hz
  rw [hq, natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero c)) hz, natDegree_pow,
    natDegree_X_sub_C] at hp
  apply Alternation.unique_increasing hx (show Q.natDegree < 2*m-1 by omega)
  intro i
  have h := hs i
  rw [hq, eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_left_comm] at h
  exact nonpos_of_mul_nonpos_right h (sq_pos_of_ne_zero (sub_ne_zero.mpr (hxc i)))

private theorem capped_polynomial (ht : Trig m f) (hf : ∀ t, f t ≤ f 0)
    (hz : 0 ∈ window a) :
    ∃ P : ℝ[X], P.natDegree ≤ 2*m ∧ P.eval (coord a 0) = 0 ∧
      P.derivative.eval (coord a 0) = 0 ∧
      ∀ t ∈ window a, P.eval (coord a t) = (1 + coord a t ^ 2)^m * (f t - f 0) := by
  obtain ⟨P,hP,hval⟩ := (ht.sub (Trig.const m (f 0))) (chart a)
  have he (t : ℝ) (hh : t ∈ window a) :
      P.eval (coord a t) = (1 + coord a t ^ 2)^m * (f t - f 0) := by
    rw [hval, angle_coord hh]
  have h0 : P.eval (coord a 0) = 0 := by simp [he 0 hz]
  have hmax : IsLocalMax (fun y => P.eval y) (coord a 0) := by
    apply Filter.Eventually.of_forall
    intro y
    change P.eval y ≤ P.eval (coord a 0)
    rw [h0, hval]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hf _))
  exact ⟨P,hP,h0,hmax.hasDerivAt_eq_zero (P.hasDerivAt _),he⟩

/-- Riesz's sharp case. Zero is a point of maximum modulus with positive value,
and the zero at −r is at distance at most a = π/(2m). The interval of equality
below contains the zero, all the other cosine extrema, and the positive half-circle. -/
theorem rigidity (hm : 0 < m) (ha : 0 < a) (he : (m : ℝ) * a = π / 2)
    (hr : 0 < r) (hu : r ≤ a) (ht : Trig m f)
    (hf : ∀ t, |f t| ≤ f 0) (hz : f (-r) = 0) :
    ∀ t ∈ Icc (-a) (π/2), f t = f 0 * cos (m * t) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hw (t : ℝ) (hh : t ∈ Icc (-a) (π/2)) : t ∈ window a := by
    unfold window chart
    constructor <;> linarith [hh.1, hh.2, mul_le_mul_of_nonneg_right hm' ha.le, pi_pos]
  have hz0 := hw 0 ⟨by linarith, by positivity⟩
  have hf0 : 0 ≤ f 0 := (abs_nonneg _).trans (hf 0)
  let g : ℝ → ℝ := fun t => f 0 * cos (m * t)
  have hg0 : g 0 = f 0 := by simp [g]
  have hg (t : ℝ) : g t ≤ g 0 := by
    rw [hg0]
    exact mul_le_of_le_one_right hf0 (cos_le_one _)
  have hgt : Trig m g := (trig_harmonics m).1.scale _
  obtain ⟨P,hP,hP0,hPd,hPv⟩ := capped_polynomial ht
    (fun t => (le_abs_self _).trans (hf t)) hz0
  obtain ⟨Q,hQ,hQ0,hQd,hQv⟩ := capped_polynomial hgt hg hz0
  have hd (t : ℝ) (hh : t ∈ window a) :
      (P-Q).eval (coord a t) = (1 + coord a t ^ 2)^m * (f t - f 0 * cos (m*t)) := by
    rw [eval_sub, hPv t hh, hQv t hh, hg0]
    unfold g
    ring
  have hid : P - Q = 0 := by
    apply polynomial_identity (c := coord a 0) (m := m)
      (x := fun i => coord a (grid a r i)) ((natDegree_sub_le _ _).trans (max_le hP hQ))
    · rw [eval_sub, hP0, hQ0, sub_self]
    · rw [map_sub, eval_sub, hPd, hQd, sub_self]
    · intro i j hij
      exact coord_strict a (grid_mem hm ha he hr hu i) (grid_mem hm ha he hr hu j)
        (grid_strict m ha hr hij)
    · intro i hi
      exact grid_ne_zero ha hr i ((coord_strict a).injOn (grid_mem hm ha he hr hu i) hz0 hi)
    · intro i
      rw [hd _ (grid_mem hm ha he hr hu i), mul_left_comm]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (grid_sign ha he hr hu hf hz i)
  intro t hh
  have hh' := hd t (hw t hh)
  rw [hid, eval_zero] at hh'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh'.symm).resolve_left (by positivity))

theorem separation (hm : 0 < m) (ha : 0 < a) (he : (m : ℝ) * a = π / 2)
    (hr : 0 < r) (ht : Trig m f) (hf : ∀ t, |f t| ≤ f 0)
    (hp : 0 < f 0) (hz : f (-r) = 0) : a ≤ r := by
  by_contra! h
  have hi := rigidity hm ha he hr h.le ht hf hz (-r) ⟨by linarith, by linarith [pi_pos]⟩
  rw [hz, mul_neg, cos_neg] at hi
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hc : 0 < cos ((m : ℝ)*r) :=
    cos_pos_of_mem_Ioo ⟨by linarith [mul_pos hm' hr, pi_pos],
      (mul_lt_mul_of_pos_left h hm').trans_eq he⟩
  exact (mul_pos hp hc).ne hi

end Lottes.Riesz
