import OMAReductions.R_oeis_a257902_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Step oeis-a257902.R1.H1.R1.H1.R1.H2.R1.H1
-- Credit: @neurofoo
-- Source: https://oeis.org/A257902
-- Credit: @Zihanbubu (mass, spend, energy, count and the original budget)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403281 (via LTS Wiki)
-- Credit: @perturbedmuffin (the greedy step lemmas from R1)

/-!
Only a jump strictly longer than z can need an old position at gap z.
For the descent cost center the offsets x(i)-i at any c. The two endpoints
contribute one-sided terms, with the starting term subtracted.
At N=3z these refinements give a sufficient test with numerator
25z²+75z+36 in place of 24z²+36z and the same denominator 18.
-/

namespace KimberlingCentered
open OMA.S_oeis_a257902
open OMA.R_oeis_a257902_R1
open Finset
open scoped Classical

-- Credit: @Zihanbubu
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403281 (via LTS Wiki)
private theorem mass (s : Finset ℕ) (g : ℕ → ℤ) (inj : Function.Injective g)
    (pos : ∀ i ∈ s, 0 < g i) :
    (s.card : ℤ) * (s.card + 1 : ℤ) ≤ 2 * ∑ i ∈ s, g i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨i,hi,hm⟩ := s.exists_max_image g ne
      have sub : s.image g ⊆ Icc (1 : ℤ) (g i) := by
        intro z hz
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
        exact mem_Icc.mpr ⟨pos j hj,hm j hj⟩
      have C := card_le_card sub
      rw [card_image_of_injective _ inj, Int.card_Icc] at C
      have L : (s.card : ℤ) ≤ g i := by have := pos i hi; omega
      have K := ih (s.erase i) (erase_ssubset hi)
        (fun j hj => pos j (mem_of_mem_erase hj))
      have E : ((s.erase i).card : ℤ) = s.card - 1 := by
        have := card_erase_add_one hi
        omega
      rw [E] at K
      rw [← sum_erase_add _ _ hi]
      nlinarith
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simp

theorem spend (N : ℕ) (c : ℤ) :
    max 0 c + (∑ i ∈ range N, if y 0 0 (i+1) < 0 then 1 - y 0 0 (i+1) else 0) ≤
      (∑ i ∈ range N, |x 0 0 i - (i:ℤ) - c|) + max 0 ((N:ℤ) + c - x 0 0 N) := by
  induction N with
  | zero => simp [x,state]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    have step := x_succ 0 0 n
    have cost :
        max 0 ((n:ℤ) + c - x 0 0 n) +
          (if y 0 0 (n+1) < 0 then 1 - y 0 0 (n+1) else 0) ≤
        |x 0 0 n - (n:ℤ) - c| + max 0 (((n+1:ℕ):ℤ) + c - x 0 0 (n+1)) := by
      rw [abs_eq_max_neg]
      split <;> omega
    linarith

theorem energy (N : ℕ) (c : ℤ) :
    let D := ((range N).filter fun i => y 0 0 (i+1) < 0).card
    (D:ℤ) * (D+3:ℤ) ≤ 2 * ((∑ i ∈ range N, |x 0 0 i - (i:ℤ) - c|) +
      max 0 ((N:ℤ) + c - x 0 0 N) - max 0 c) := by
  let V := (range N).filter fun i => y 0 0 (i+1) < 0
  have H := mass V (fun i => -y 0 0 (i+1))
    (fun i j h => Nat.succ.inj (y_inj 0 0 (neg_injective h)))
    (fun i hi => neg_pos.mpr (mem_filter.mp hi).2)
  have K : (∑ i ∈ V, (1 - y 0 0 (i+1))) ≤
      (∑ i ∈ range N, |x 0 0 i - (i:ℤ) - c|) + max 0 ((N:ℤ) + c - x 0 0 N) - max 0 c := by
    dsimp only [V]
    rw [sum_filter]
    linarith only [spend N c]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at K
  rw [sum_neg_distrib] at H
  change (V.card:ℤ)*(V.card+3:ℤ) ≤ _
  linarith

theorem crossing_count (z : ℤ) (hz : 0 < z) (N : ℕ)
    (miss : ∀ i ≤ N, y 0 0 i ≠ z) :
    N+1 ≤ z.toNat + ((range N).filter fun i => z < y 0 0 (i+1) ∧ ∃ j < i, x 0 0 j = x 0 0 i + z).card +
      ((range N).filter fun i => y 0 0 (i+1) < 0).card := by
  let V := (range N).filter fun i => y 0 0 (i+1) < 0
  let B := (range N).filter fun i => z < y 0 0 (i+1) ∧ ∃ j < i, x 0 0 j = x 0 0 i + z
  let R := (range N).filter fun i => 0 < y 0 0 (i+1) ∧ y 0 0 (i+1) < z
  have few : R.card ≤ (Ioo (0:ℤ) z).card := by
    apply card_le_card_of_injOn (fun i => y 0 0 (i+1))
    · exact fun i hi => mem_Ioo.mpr (mem_filter.mp hi).2
    · exact fun i _ j _ h => Nat.succ.inj (y_inj 0 0 h)
  rw [Int.card_Ioo] at few
  have sub : range N ⊆ R ∪ B ∪ V := by
    intro i hi
    by_cases hd : y 0 0 (i+1) < 0
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,hd⟩)
    apply mem_union_left
    by_cases small : y 0 0 (i+1) < z
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,
        lt_of_le_of_ne (not_lt.mp hd) (y_ne_zero 0 0 i).symm, small⟩)
    have big : z < y 0 0 (i+1) :=
      lt_of_le_of_ne (not_lt.mp small) (miss (i+1) (by have := mem_range.mp hi; omega)).symm
    apply mem_union_right
    refine mem_filter.mpr ⟨hi,big,?_⟩
    by_contra old
    have fresh : ∀ j ≤ i, x 0 0 j ≠ x 0 0 i + z := by
      intro j hj eq
      exact old ⟨j,lt_of_le_of_ne hj (by rintro rfl; omega),eq⟩
    have hx : 0 ≤ x 0 0 i := by
      cases i with
      | zero => exact le_rfl
      | succ i => exact (x_pos 0 0 i).le
    have hN := mem_range.mp hi
    have le := (spec 0 0 i).2 z (by omega) (fun j hj => miss j (by omega)) fresh
    exact big.not_ge le
  have c := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at c
  have b := card_union_le R B
  change N+1 ≤ z.toNat + B.card + V.card
  omega

/-- A test for each individual deadline. The center is free to depend on z. -/
theorem deadline (z c : ℤ) (hz : 0 < z)
    (pairs : 3 * ((range (3*z.toNat)).filter fun i =>
      z < y 0 0 (i+1) ∧ ∃ j < i, x 0 0 j = x 0 0 i + z).card ≤ z.toNat)
    (cost : 18 * ((∑ i ∈ range (3*z.toNat), |x 0 0 i - (i:ℤ) - c|) +
      max 0 (((3*z.toNat:ℕ):ℤ) + c - x 0 0 (3*z.toNat)) - max 0 c) <
        25*z^2 + 75*z + 36) :
    ∃ i ≤ 3*z.toNat, y 0 0 i = z := by
  by_contra! miss
  have a := crossing_count z hz (3*z.toNat) miss
  let D := ((range (3*z.toNat)).filter fun i => y 0 0 (i+1) < 0).card
  have lower : 5*z + 3 ≤ 3*(D:ℤ) := by dsimp only [D]; omega
  have sq := mul_self_le_mul_self (by omega : 0 ≤ 5*z+3) lower
  have b := energy (3*z.toNat) c
  change (D:ℤ)*(D+3:ℤ) ≤ _ at b
  nlinarith only [lower,sq,b,cost]

end KimberlingCentered

open OMA.S_oeis_a257902 Finset
open scoped Classical

theorem OMA.solution : OMA.R_oeis_a257902_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z hz N miss
  constructor
  · have sub : ((range N).filter fun i =>
        z < y 0 0 (i+1) ∧ ∃ j < i, x 0 0 j = x 0 0 i + z) ⊆
        ((range N).filter fun i => ∃ j < i, x 0 0 j = x 0 0 i + z) := by
      intro i hi
      obtain ⟨hr,_,hj⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hr,hj⟩
    exact (KimberlingCentered.crossing_count z hz N miss).trans
      (Nat.add_le_add (Nat.add_le_add le_rfl (card_le_card sub)) le_rfl)
  · refine (KimberlingCentered.energy N 0).trans ?_
    rw [sum_range_succ]
    simp only [sub_zero, add_zero, max_self]
    have last : max 0 ((N:ℤ) - x 0 0 N) ≤ |x 0 0 N - (N:ℤ)| := by
      rw [abs_eq_max_neg]
      omega
    omega
