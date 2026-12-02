import OMAReductions.R_oeis_a218007_R1

-- These smaller primes suffice for all the even numbers from 8 through 3000.
private def smallPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67, 73, 103]

private def summands (n : ℕ) : Finset ℕ :=
  if n ≤ 7 then
    if n = 4 then {1, 3} else if n = 6 then {1, 5} else {n}
  else
    let e := n - n % 2
    let p := (smallPrimes.find? fun p => decide (p < e - p ∧ (e - p).Prime)).getD 0
    let pair : Finset ℕ := {p, e - p}
    if n % 2 = 0 then pair else insert 1 pair

private abbrev Represents (n : ℕ) (S : Finset ℕ) : Prop :=
  0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = n

-- Check the witnesses in blocks of 100 to bound each kernel computation.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ b : Fin 30, ∀ i : Fin 100,
    let n := 100 * b.val + i.val + 1
    Represents n (summands n) := by
  intro b
  fin_cases b <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a218007_R1.H1 := by
  intro n hn hmax
  let b : Fin 30 := ⟨(n - 1) / 100, by omega⟩
  let i : Fin 100 := ⟨(n - 1) % 100, Nat.mod_lt _ (by decide)⟩
  have h : 100 * b.val + i.val + 1 = n := by dsimp [b, i]; omega
  have hs : Represents (100 * b.val + i.val + 1) (summands (100 * b.val + i.val + 1)) :=
    checked b i
  rw [h] at hs
  exact ⟨summands n, hs⟩
