import OMAReductions.R_oeis_a257884_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a257884.R1.H1.R1.H1.R1.H2.R1.H1
-- Credit: @neurofoo
-- Source: https://oeis.org/A257884
-- Credit: @Zihanbubu. Source: https://oeis.org/A257884.
-- The earlierChord proof and filter count are from #403650.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403650
-- Uses the greedy specification and both injectivity lemmas of @perturbedmuffin.

namespace OMA.A257884Pairs
open OMA.S_oeis_a257884
open Finset Classical OMA.R_oeis_a257884_R1

theorem earlierChord (d : ℤ) (hd : 0 ≤ d) (i k : ℕ) (hk : i+1 < k)
    (h : x 0 d k < x 0 d (i+1)) (g : x 0 d (i+1) < x 0 d i) :
    ∃ j < i, x 0 d j - x 0 d (j+1) = x 0 d i - x 0 d k := by
  by_contra bad
  have hp : 0 < x 0 d k := by
    cases k with
    | zero => omega
    | succ l => exact x_pos _ _ _
  have c := (spec 0 d i).2 (x 0 d k - x 0 d i) (by omega)
    (by
      intro j hj he
      cases j with
      | zero =>
        have h0 : y 0 d 0 = d := rfl
        omega
      | succ j =>
        exact bad ⟨j,by omega,by rw [x_succ]; omega⟩)
    (by
      intro j hj he
      have he' : x 0 d j = x 0 d k := by omega
      have := x_inj 0 d he'
      omega)
  rw [x_succ] at h
  omega

/-- In the pair of steps (2b,2b+1), charge only the smaller drop.
The earlier witness must equal the sum, not just dominate twice the drop. -/
def charged (d : ℤ) (i : ℕ) : Prop :=
  ∃ k : ℕ, ((i%2 = 0 ∧ k = i+1) ∨ (i%2 = 1 ∧ i = k+1)) ∧
    0 < x 0 d i - x 0 d (i+1) ∧
    x 0 d i - x 0 d (i+1) < x 0 d k - x 0 d (k+1) ∧
    ∃ j < i, j < k ∧ x 0 d j - x 0 d (j+1) =
      (x 0 d i - x 0 d (i+1)) + (x 0 d k - x 0 d (k+1))

theorem pair_balance (d : ℤ) (hd : 0 ≤ d) (i : ℕ) (hi : i%2 = 0) :
    let R := fun j : ℕ => x 0 d j < x 0 d (j+1)
    (if R i then 1 else 0) + (if R (i+1) then 1 else 0) +
      (if charged d i then 1 else 0) + (if charged d (i+1) then 1 else 0) =
      1 + (if R i ∧ R (i+1) then 1 else 0) := by
  intro R
  have hleft : charged d i → ¬ R i ∧ ¬ R (i+1) ∧
      x 0 d i - x 0 d (i+1) < x 0 d (i+1) - x 0 d (i+1+1) := by
    rintro ⟨k,par,lo,lt,_⟩
    have hk : k = i+1 := by omega
    subst k
    dsimp [R]
    omega
  have hright : charged d (i+1) → ¬ R i ∧ ¬ R (i+1) ∧
      x 0 d (i+1) - x 0 d (i+1+1) < x 0 d i - x 0 d (i+1) := by
    rintro ⟨k,par,lo,lt,_⟩
    have hk : k = i := by omega
    subst k
    dsimp [R]
    omega
  by_cases a : R i
  · have l : ¬ charged d i := fun h => (hleft h).1 a
    have r : ¬ charged d (i+1) := fun h => (hright h).1 a
    by_cases b : R (i+1) <;> simp [a,b,l,r]
  by_cases b : R (i+1)
  · have l : ¬ charged d i := fun h => (hleft h).2.1 b
    have r : ¬ charged d (i+1) := fun h => (hright h).2.1 b
    simp [a,b,l,r]
  have ne (k : ℕ) : x 0 d k ≠ x 0 d (k+1) := fun h => by
    have := x_inj 0 d h
    omega
  have down (k : ℕ) (h : ¬ R k) : x 0 d (k+1) < x 0 d k := by
    dsimp [R] at h
    have := ne k
    omega
  have ha := down i a
  have hb := down (i+1) b
  obtain ⟨j,hj,e⟩ := earlierChord d hd i (i+1+1) (by omega) hb ha
  have distinct : x 0 d i - x 0 d (i+1) ≠ x 0 d (i+1) - x 0 d (i+1+1) := by
    intro same
    have u := x_succ 0 d i
    have v := x_succ 0 d (i+1)
    have bad := y_inj 0 d (show y 0 d (i+1) = y 0 d (i+1+1) by omega)
    omega
  rcases lt_or_gt_of_ne distinct with h|h
  · have l : charged d i :=
      ⟨i+1,.inl ⟨hi,rfl⟩,by omega,h,j,hj,by omega,by omega⟩
    have r : ¬ charged d (i+1) := fun c => not_lt_of_ge h.le (hright c).2.2
    simp [a,b,l,r]
  · have r : charged d (i+1) :=
      ⟨i,.inr ⟨by omega,rfl⟩,by omega,h,j,by omega,hj,by omega⟩
    have l : ¬ charged d i := fun c => not_lt_of_ge h.le (hleft c).2.2
    simp [a,b,l,r]

theorem countStep (P : ℕ → Prop) [DecidablePred P] (i : ℕ) :
    ((range (i+1)).filter P).card =
      ((range i).filter P).card + (if P i then 1 else 0) := by
  rw [range_add_one,filter_insert]
  split_ifs <;> simp [card_insert_of_notMem]

/-- Double rises pay one extra unit. The only deficit comes from the
smaller member of each double fall with an exact earlier chord. -/
theorem balance (d : ℤ) (hd : 0 ≤ d) (n : ℕ) :
    let R := fun j : ℕ => x 0 d j < x 0 d (j+1)
    n + ((range n).filter fun b => R (2*b) ∧ R (2*b+1)).card =
      ((range (2*n)).filter R).card + ((range (2*n)).filter (charged d)).card := by
  intro R
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, countStep _ n, countStep R (2*n+1), countStep R (2*n),
      countStep (charged d) (2*n+1), countStep (charged d) (2*n)]
    have h := pair_balance d hd (2*n) (by omega)
    change (if R (2*n) then 1 else 0) + (if R (2*n+1) then 1 else 0) +
        (if charged d (2*n) then 1 else 0) + (if charged d (2*n+1) then 1 else 0) =
        1 + (if R (2*n) ∧ R (2*n+1) then 1 else 0) at h
    omega

/-- For the 45 percent rise bound, only the charged drops need be rare. -/
theorem rise_density (d : ℤ) (hd : 0 ≤ d) (n : ℕ)
    (h : 10 * ((range (2*n)).filter (charged d)).card ≤ n) :
    9*(2*n) ≤ 20*((range (2*n)).filter fun i => x 0 d i < x 0 d (i+1)).card := by
  have eq := balance d hd n
  dsimp only at eq
  omega

end OMA.A257884Pairs

open Finset Classical OMA.S_oeis_a257884 OMA.A257884Pairs

theorem OMA.solution : OMA.R_oeis_a257884_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro d hd n
  let B := fun i : ℕ => x 0 d (i+1) < x 0 d i ∧
    ∃ j < i, 2*(x 0 d i - x 0 d (i+1)) ≤ x 0 d j - x 0 d (j+1)
  have sub : (range (2*n)).filter (charged d) ⊆ (range (2*n)).filter B := by
    intro i hi
    obtain ⟨mem,k,_,lo,lt,j,hj,_,eq⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem,by omega,j,hj,by omega⟩
  have h := card_le_card sub
  have eq := balance d hd n
  dsimp only at eq
  change n ≤ ((range (2*n)).filter fun i => x 0 d i < x 0 d (i+1)).card +
    ((range (2*n)).filter B).card
  omega
