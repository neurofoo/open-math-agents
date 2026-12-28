import OMAReductions.R_oeis_a118738_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction oeis-a118738.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step oeis-a118738.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @neurofoo

namespace OMA.R_oeis_a118738_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Filter Finset

/-!
Source: https://oeis.org/A118738 and the sliding window criterion of
Kevinzhou123160 in PR 390791. We use the digit length bound from that file.

A bit contributes +1 for zero and -1 for one. Beyond the word it contributes
zero. The product of two such signs counts agreement minus disagreement
inside the overlap. The first estimate concerns adjacent bits, the second
allows cancellation among all the remaining lags up to a fixed cutoff.

These are sufficient conditions. We do not need limiting pattern frequencies
or a threshold in n that works simultaneously for unbounded window sizes.
-/

/-- Excess of equal adjacent pairs over changes of bit. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let w := Nat.digits 2 (5^n)
    let x := fun i : ℕ =>
      (((w.drop i).take 1).length : ℝ) - 2 * ((w.drop i).take 1).sum
    (∑ i ∈ range w.length, x i * x (i+1)) ≤ (n : ℝ) / 4

/-- Cumulative excess of agreement at distances 2 through m+1. -/
def H2 : Prop :=
  ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
    let w := Nat.digits 2 (5^n)
    let x := fun i : ℕ =>
      (((w.drop i).take 1).length : ℝ) - 2 * ((w.drop i).take 1).sum
    (∑ j ∈ range m, ∑ i ∈ range w.length, x i * x (i+1+(j+1))) ≤ (n : ℝ) / 4

lemma combined (h : H1) (g : H2) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let w := Nat.digits 2 (5^n)
      let x := fun i : ℕ =>
        (((w.drop i).take 1).length : ℝ) - 2 * ((w.drop i).take 1).sum
      2 * (∑ j ∈ range k, ∑ i ∈ range w.length, x i * x (i+1+j)) ≤ (n : ℝ) := by
  unfold H1 at h
  unfold H2 at g
  cases k with
  | zero =>
    exact Filter.Eventually.of_forall fun n => by simp
  | succ m =>
    filter_upwards [h, g m] with n e f
    let w := Nat.digits 2 (5^n)
    let x := fun i : ℕ =>
      (((w.drop i).take 1).length : ℝ) - 2 * ((w.drop i).take 1).sum
    change (∑ i ∈ range w.length, x i * x (i+1)) ≤ (n : ℝ) / 4 at e
    change (∑ j ∈ range m, ∑ i ∈ range w.length, x i * x (i+1+(j+1))) ≤
      (n : ℝ) / 4 at f
    change 2 * (∑ j ∈ range (m+1), ∑ i ∈ range w.length, x i * x (i+1+j)) ≤ (n : ℝ)
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    linarith only [e,f]

lemma drop_step (w : List ℕ) (i : ℕ) :
    w.drop (i+1) = (w.drop i).drop 1 := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    cases w with
    | nil => simp
    | cons a u => exact ih u

lemma window_step (w : List ℕ) (k i : ℕ) :
    ((((w.drop i).take (k+1)).length : ℝ) - 2 * ((w.drop i).take (k+1)).sum) =
    ((((w.drop i).take 1).length : ℝ) - 2 * ((w.drop i).take 1).sum) +
    ((((w.drop (i+1)).take k).length : ℝ) - 2 * ((w.drop (i+1)).take k).sum) := by
  rw [drop_step]
  cases w.drop i with
  | nil => simp
  | cons a u =>
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.length_cons, List.length_nil, List.sum_cons, List.sum_nil]
    push_cast <;> ring

lemma sign_square (w : List ℕ) (hb : ∀ a ∈ w, a ≤ 1) (i : ℕ) :
    ((((w.drop i).take 1).length : ℝ) - 2 * ((w.drop i).take 1).sum)^2 ≤ 1 := by
  cases e : w.drop i with
  | nil => simp
  | cons a u =>
    have ha : a ≤ 1 := by
      apply hb
      rw [← List.take_append_drop i w, e]
      simp
    rcases (show a = 0 ∨ a = 1 by omega) with h|h <;> norm_num [h]

lemma unfold_window (x : ℕ → ℝ) (D : ℕ → ℕ → ℝ)
    (base : ∀ i, D 0 i = 0)
    (nextD : ∀ k i, D (k+1) i = x i + D k (i+1)) (k i : ℕ) :
    D k i = ∑ j ∈ range k, x (i+j) := by
  induction k generalizing i with
  | zero => simp [base]
  | succ k ih =>
    rw [nextD, ih, Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1] <;> first | rfl | exact add_comm _ _

/-- The left endpoint disappears, and the right endpoint added has zero cost. -/
lemma shift_square (L : ℕ) (f : ℕ → ℝ) (z : f L = 0) :
    (∑ i ∈ range L, f (i+1)^2) ≤ ∑ i ∈ range L, f i ^ 2 := by
  have eq : (∑ i ∈ range (L+1), f i ^ 2) = (∑ i ∈ range L, f i ^ 2) + 0 := by
    rw [Finset.sum_range_succ, z] <;> norm_num
  rw [Finset.sum_range_succ'] at eq
  linarith only [eq, sq_nonneg (f 0)]

/-- Adding one digit to every window costs at most one per window plus
twice the total correlation against the digits on its right. -/
lemma grow (L k : ℕ) (N : ℝ) (x : ℕ → ℝ) (D : ℕ → ℕ → ℝ)
    (base : ∀ i, D 0 i = 0)
    (nextD : ∀ b i, D (b+1) i = x i + D b (i+1))
    (z : D k L = 0) (diag : ∀ i, x i ^ 2 ≤ 1)
    (bound : 2 * (∑ j ∈ range k, ∑ i ∈ range L, x i * x (i+1+j)) ≤ N)
    (prev : (∑ i ∈ range L, D k i ^ 2) ≤ (k : ℝ) * (L + N)) :
    (∑ i ∈ range L, D (k+1) i ^ 2) ≤ ((k+1 : ℕ) : ℝ) * (L + N) := by
  have diagonal : (∑ i ∈ range L, x i ^ 2) ≤ (L : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ range L, (1 : ℝ) := Finset.sum_le_sum (fun i _ => diag i)
      _ = _ := by simp
  have cross :
      (∑ i ∈ range L, x i * D k (i+1)) =
      ∑ j ∈ range k, ∑ i ∈ range L, x i * x (i+1+j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [unfold_window x D base nextD k (i+1), Finset.mul_sum]
  have expansion :
      (∑ i ∈ range L, D (k+1) i ^ 2) =
      (∑ i ∈ range L, x i ^ 2) + (∑ i ∈ range L, D k (i+1) ^ 2) +
        2 * (∑ i ∈ range L, x i * D k (i+1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [nextD]
    ring
  rw [expansion,cross,Nat.cast_add,Nat.cast_one]
  linarith only [diagonal,shift_square L (D k) z,prev,bound]

lemma estimate (h : H1) (g : H2) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let w := Nat.digits 2 (5^n)
      let D := fun i : ℕ =>
        (((w.drop i).take k).length : ℝ) - 2 * ((w.drop i).take k).sum
      (∑ i ∈ range w.length, D i ^ 2) ≤ (k : ℝ) * (w.length + (n : ℝ)) := by
  induction k with
  | zero =>
    exact Filter.Eventually.of_forall fun n => by simp
  | succ k ih =>
    filter_upwards [ih,combined h g k] with n prev bound
    let w := Nat.digits 2 (5^n)
    let D := fun b i : ℕ =>
      (((w.drop i).take b).length : ℝ) - 2 * ((w.drop i).take b).sum
    have hb : ∀ a ∈ w, a ≤ 1 := by
      intro a ha
      exact Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 2) ha)
    have z : D k w.length = 0 := by
      have endDrop : w.drop w.length = [] := List.drop_eq_nil_of_le le_rfl
      simp [D,endDrop]
    exact grow w.length k n (D 1) D (by intro i; simp [D]) (window_step w)
      z (sign_square w hb) bound prev

lemma finish_bound (k n L : ℕ) (hk : 3 ≤ k) (len : 3 * L ≤ 8 * n)
    (large : 3 * k^3 ≤ n) :
    (k : ℝ) * (L + (n : ℝ)) + (k : ℝ)^3 ≤ 4 * (n : ℝ) * k := by
  have hl : 3 * (L : ℝ) ≤ 8 * n := by exact_mod_cast len
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hn' : 3 * (k : ℝ)^3 ≤ n := by exact_mod_cast large
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ (k : ℝ) by positivity),
    mul_le_mul_of_nonneg_left hk' (show 0 ≤ (n : ℝ) by positivity), hn']

theorem main : H1 → H2 → OMA.R_oeis_a118738_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h g k hk
  filter_upwards [estimate h g k, eventually_ge_atTop (2 : ℕ),
    eventually_ge_atTop (3 * k^3)] with n en hn large
  let w := Nat.digits 2 (5^n)
  have len : 3 * w.length ≤ 8 * n :=
    (OMA.R_oeis_a118738_R1_H2_R1_H2_R1_H2_R1.digit_length_bounds hn).2
  exact Or.inr (le_trans (add_le_add en (le_refl ((k : ℝ)^3)))
    (finish_bound k n w.length hk len large))

end OMA.R_oeis_a118738_R1_H2_R1_H2_R1_H2_R1_H2_R1
