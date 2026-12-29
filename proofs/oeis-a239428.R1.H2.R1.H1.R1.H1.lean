import OMAReductions.R_oeis_a239428_R1_H2_R1_H1_R1
import Mathlib

-- Step oeis-a239428.R1.H2.R1.H1.R1.H1
-- Credit: @neurofoo
-- Source: https://oeis.org/A239428
-- Extends the paired count of @Zihanbubu. The interval reindexing
-- and prime-indicator calculation below adapt the parent's paired lemma.
-- Credit: @Zihanbubu
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403117
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386638

namespace Rectangles239428
open Finset OMA.S_oeis_a239428

lemma tile (f : ℕ → ℕ) (L s : ℕ) :
    (∑ i ∈ range s, ∑ u ∈ range L, f (L*i+u)) =
      ∑ t ∈ range (L*s), f t := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]

/-- Offset u puts the R possible partners on diagonals u through u+R-1. -/
lemma window (f : ℕ → ℕ) (u L R : ℕ) (hu : u < L) :
    (∑ v ∈ range R, f (u+v)) ≤ ∑ j ∈ range (L+R-1), f j := by
  calc
    _ ≤ ∑ j ∈ range (u+R), f j := by
      rw [sum_range_add]
      exact Nat.le_add_left _ _
    _ ≤ _ := by
      apply sum_le_sum_of_subset
      intro j hj
      simp only [mem_range] at hj ⊢
      omega

/-- Rectangles of arbitrary widths, with independent weights on the
    two summands. The right windows may overlap. Left slots distinguish
    different blocks, and within a row the diagonal identifies the partner. -/
theorem strip (P Q : ℕ → ℕ) (n L R s : ℕ) (hs : L*s ≤ n) :
    (∑ i ∈ range s,
      (∑ u ∈ range L, P (L*i+u+1)) * (∑ v ∈ range R, Q (n-(L*i+1)+v))) ≤
    ∑ t ∈ range (L*s), ∑ j ∈ range (L+R-1), P (t+1) * Q (n+j-(t+1)) := by
  let F := fun j t : ℕ => P (t+1) * Q (n+j-(t+1))
  have row (i u : ℕ) (hi : i < s) (hu : u < L) :
      P (L*i+u+1) * (∑ v ∈ range R, Q (n-(L*i+1)+v)) ≤
        ∑ j ∈ range (L+R-1), F j (L*i+u) := by
    have room := Nat.mul_le_mul_left L (show i+1 ≤ s by omega)
    rw [Nat.mul_succ] at room
    rw [mul_sum]
    refine le_trans (le_of_eq ?_) (window (fun j => F j (L*i+u)) u L R hu)
    apply sum_congr rfl
    intro v _
    have e : n-(L*i+1)+v = n+(u+v)-(L*i+u+1) := by omega
    unfold F
    rw [e]
  let G := fun t => ∑ j ∈ range (L+R-1), F j t
  change _ ≤ ∑ t ∈ range (L*s), G t
  rw [← tile G L s]
  apply sum_le_sum
  intro i hi
  rw [sum_mul]
  exact sum_le_sum (fun u hu => row i u (mem_range.mp hi) (mem_range.mp hu))

/-- Each strip sits in the half-convolutions whenever the left endpoints
    stay in the first half. -/
theorem rectangles (P Q : ℕ → ℕ) (n L R s : ℕ) (hs : L*s ≤ n/2) :
    (∑ i ∈ range s,
      (∑ u ∈ range L, P (L*i+u+1)) * (∑ v ∈ range R, Q (n-(L*i+1)+v))) ≤
    ∑ j ∈ range (L+R-1), ∑ t ∈ range ((n+j)/2), P (t+1) * Q (n+j-(t+1)) := by
  calc
    _ ≤ ∑ t ∈ range (L*s), ∑ j ∈ range (L+R-1), P (t+1) * Q (n+j-(t+1)) :=
      strip P Q n L R s (by omega)
    _ = ∑ j ∈ range (L+R-1), ∑ t ∈ range (L*s), P (t+1) * Q (n+j-(t+1)) :=
      sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      apply sum_le_sum_of_subset
      intro t ht
      simp only [mem_range] at ht ⊢
      omega

lemma indicator (m : ℕ) :
    let P := fun k => if (intervalCount k).Prime then 1 else 0
    (∑ t ∈ range (m/2), P (t+1) * P (m-(t+1))) = a m := by
  intro P
  let F := fun k => P k * P (m-k)
  have eq : (∑ t ∈ range (m/2), F (t+1)) = ∑ k ∈ Icc 1 (m/2), F k := by
    apply sum_bij' (fun i _ => i+1) (fun k _ => k-1)
    all_goals intro i hi
    all_goals first | rfl | (simp only [mem_Icc, mem_range] at hi ⊢; omega)
  have count : (∑ k ∈ Icc 1 (m/2), if (intervalCount k).Prime ∧
      (intervalCount (m-k)).Prime then 1 else 0) = a m := by
    rw [sum_boole]
    simp [a]
  change (∑ t ∈ range (m/2), F (t+1)) = a m
  rw [eq, ← count]
  apply sum_congr rfl
  intro k _
  by_cases x : (intervalCount k).Prime <;>
    by_cases y : (intervalCount (m-k)).Prime <;> simp [F,P,x,y]

/-- Any rectangle sizes give a lower bound for consecutive terms of A239428. -/
theorem consecutive (n L R s : ℕ) (hs : L*s ≤ n/2) :
    let P := fun k => if (intervalCount k).Prime then 1 else 0
    (∑ i ∈ range s,
      (∑ u ∈ range L, P (L*i+u+1)) * (∑ v ∈ range R, P (n-(L*i+1)+v))) ≤
    ∑ j ∈ range (L+R-1), a (n+j) := by
  intro P
  refine (rectangles P P n L R s hs).trans_eq ?_
  exact sum_congr rfl fun j _ => indicator (n+j)

/-- A 1 by 3 rectangle uses every interior pair. The only missing
    pairs are a central term on the last diagonal and, for odd n,
    one more central term on the middle diagonal. -/
theorem three_exact (n : ℕ) :
    let P := fun k => if (intervalCount k).Prime then 1 else 0
    let s := n/2
    a n + a (n+1) + a (n+2) =
      (∑ t ∈ range s, P (t+1) *
        (P (n-(t+1)) + P (n+1-(t+1)) + P (n+2-(t+1)))) +
      (if n%2 = 1 then P (s+1) * P (n+1-(s+1)) else 0) +
      P (s+1) * P (n+2-(s+1)) := by
  intro P s
  let F := fun m t : ℕ => P (t+1) * P (m-(t+1))
  have diag (m : ℕ) : (∑ t ∈ range (m/2), F m t) = a m := indicator m
  have mid : a (n+1) = (∑ t ∈ range s, F (n+1) t) +
      (if n%2 = 1 then F (n+1) s else 0) := by
    rw [← diag]
    split
    · rw [show (n+1)/2 = s+1 by unfold s; omega, sum_range_succ]
    · rw [show (n+1)/2 = s by unfold s; omega, add_zero]
  have last : a (n+2) = (∑ t ∈ range s, F (n+2) t) + F (n+2) s := by
    rw [← diag, show (n+2)/2 = s+1 by unfold s; omega, sum_range_succ]
  rw [← diag n, mid, last]
  simp only [F, s, mul_add, sum_add_distrib]
  omega

lemma two_terms (f : ℕ → ℕ) : (∑ i ∈ range 2, f i) = f 0 + f 1 := by
  rw [sum_range_succ f 1, sum_range_succ f 0, sum_range_zero, zero_add]

lemma three_terms (f : ℕ → ℕ) : (∑ i ∈ range 3, f i) = f 0 + f 1 + f 2 := by
  rw [sum_range_succ f 2, two_terms]

end Rectangles239428

open Finset OMA.S_oeis_a239428 Rectangles239428

theorem OMA.solution : OMA.R_oeis_a239428_R1_H2_R1_H1_R1.H1 := by
  intro n
  let P := fun k => if (intervalCount k).Prime then 1 else 0
  have h := Rectangles239428.consecutive n 2 2 (n/4) (by omega)
  change (∑ i ∈ range (n/4),
      (∑ u ∈ range 2, P (2*i+u+1)) * (∑ v ∈ range 2, P (n-(2*i+1)+v))) ≤
      ∑ j ∈ range 3, a (n+j) at h
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    change (P (2*i+1)+P (2*i+2))*(P (n-(2*i+1))+P (n-2*i)) = _
    rw [two_terms, two_terms, show n-(2*i+1)+1 = n-2*i by omega]
  · rw [three_terms]
