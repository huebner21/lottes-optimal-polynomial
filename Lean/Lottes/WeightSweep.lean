import Lottes.WeightBounds

/-! # Backward and forward sweeps for the whole weight table row

Each cell contains the current exponential term and its running total.
The backward sweep returns a suffix sum and the updated cells. One final
forward sweep emits β₀ through βₖ. This is a specification over the reals.
-/
noncomputable section
namespace Lottes.Weight
open Finset

abbrev Cell := ℝ × ℝ

/-- Both inputs read by a cell have already been computed when sweeping
from right to left. The extra scalar is the suffix of the old terms. -/
def sweep (scale : ℝ) : ℕ → List Cell → ℝ × List Cell
  | _, [] => (0, [])
  | i, a :: xs =>
    let (b, ys) := sweep scale (i+1) xs
    let u := scale * (i * a.1 + d i * b)
    (a.1 + b, (u, a.2 + u) :: ys)

/-- Initialization and R backward sweeps. -/
def run (k : ℕ) : ℕ → List Cell
  | 0 => (List.range' 0 (k+1)).map (fun i => (if i = k then 1 else 0, 0))
  | r+1 => (sweep (-h k / ((r : ℝ) + 1)) 0 (run k r)).2

/-- One forward pass, emitting a result before adding the current term. -/
def emit (weight : ℝ) : ℕ → ℝ → List Cell → List ℝ
  | _, _, [] => []
  | i, z, a :: xs => (1 - weight * z) :: emit weight (i+1) (z + d i * a.2) xs

def allWeights (k R : ℕ) : List ℝ := emit (w k) 0 0 (run k R)

def cells (k r i n : ℕ) : List Cell :=
  (List.range' i n).map (fun j => (v k r j, tail k j r))

def suffix (k : ℕ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range (k+1), if i ≤ j then u j else 0

theorem suffix_end (k : ℕ) (u : ℕ → ℝ) : suffix k u (k+1) = 0 := by
  apply sum_eq_zero
  intro j hj
  exact if_neg (not_le.mpr (mem_range.mp hj))

theorem suffix_step (k i : ℕ) (u : ℕ → ℝ) (hi : i ≤ k) :
    suffix k u i = u i + suffix k u (i+1) := by
  have he (j : ℕ) : (if i ≤ j then u j else 0) =
      (if j = i then u i else 0) + (if i+1 ≤ j then u j else 0) := by
    rcases lt_trichotomy j i with hj | rfl | hj
    · simp [hj.ne, not_le.mpr hj, show ¬i+1 ≤ j by omega]
    · simp
    · simp [hj.le, hj.ne', show i+1 ≤ j from hj]
  unfold suffix
  simp_rw [he]
  rw [sum_add_distrib, sum_ite_eq' _ i, if_pos (mem_range.mpr (by omega))]

theorem cells_step (k r i n : ℕ) :
    cells k r i (n+1) = (v k r i, tail k i r) :: cells k r (i+1) n := by
  simp [cells, List.range'_succ]

theorem sweep_correct (k r i n : ℕ) (hn : i + n = k + 1) :
    sweep (-h k / ((r : ℝ) + 1)) i (cells k r i n) =
    (suffix k (v k r) i, cells k (r+1) i n) := by
  induction n generalizing i with
  | zero =>
    simp only [Nat.add_zero] at hn
    subst i
    simp [suffix_end, cells, sweep]
  | succ n ih =>
    rw [cells_step, cells_step, sweep, ih (i+1) (by omega),
        suffix_step _ i _ (by omega)]
    have hu : v k (r+1) i =
        (-h k / ((r : ℝ)+1)) * (i * v k r i + d i * suffix k (v k r) (i+1)) := by
      rw [v_succ]
      rfl
    have ht : tail k i (r+1) = tail k i r + v k (r+1) i := by
      unfold tail
      rw [sum_range_succ]
    simp only [ht, hu]

theorem run_correct (k r : ℕ) : run k r = cells k r 0 (k+1) := by
  induction r with
  | zero => simp [run, cells, v_zero, tail]
  | succ r ih =>
    rw [run, ih, sweep_correct k r 0 (k+1) (by omega)]

theorem emit_correct (k r i n : ℕ) :
    emit (w k) i (∑ j ∈ range i, d j * tail k j r) (cells k r i n) =
    (List.range' i n).map (fun j => approx k j r) := by
  induction n generalizing i with
  | zero => simp [cells, emit]
  | succ n ih =>
    rw [cells_step, emit, List.range'_succ, List.map_cons]
    have H := ih (i+1)
    rw [sum_range_succ] at H
    exact congrArg (List.cons (approx k i r)) H

/-- Equality of the actual sweeps with every truncated coefficient. -/
theorem allWeights_correct (k R : ℕ) :
    allWeights k R = (List.range' 0 (k+1)).map (fun j => approx k j R) := by
  rw [allWeights, run_correct]
  simpa only [range_zero, sum_empty] using emit_correct k R 0 (k+1)

theorem run_length (k R : ℕ) : (run k R).length = k+1 := by
  simp [run_correct, cells]

theorem allWeights_length (k R : ℕ) : (allWeights k R).length = k+1 := by
  simp [allWeights_correct]

end Lottes.Weight
