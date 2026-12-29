import OMAReductions.R_oeis_a266191_R2
import Mathlib

-- Credit: @neurofoo
-- Source: https://oeis.org/A266191
-- Parent: @Magicalliuning (#344571). Related counting arguments:
-- @MonMothma1ABY (#392646), @Magicalliuning (#400074, #404015, #404027).

/-!
# A266191: growing intervals of bytes

At stage j read j consecutive bytes of the raw triple product.
An interval can grow at either end. At each scale a different order
is allowed, including most-significant byte first. Filtering the entire
interval checks the join between the new byte and the preceding window.

We count the positive part of the shortfall below one survivor in eight.
Only the aggregate weighted shortfall matters. No estimates by final bit
or by residue class are required. The multiplier is included in the size
cutoff. Both estimates remain open.
-/

namespace OMA.R_oeis_a266191_R2_H3_R3

open OMA.S_oeis_a266191
open Classical

def H1 : Prop :=
  ∀ u n : ℕ, Odd u → u ∈ terms n → ∀ K : ℕ, ∃ d : ℕ,
    let P := fun i : ℕ => u * (terms i).getLastD 0 * (terms i).dropLast.getLastD 0
    K * 8^d < ((Finset.range (16^d)).filter (fun i => P i < 256^d)).card

def H2 : Prop :=
  ∀ u n : ℕ, Odd u → u ∈ terms n → ∃ C : ℕ, ∀ d : ℕ,
    let P := fun i : ℕ => u * (terms i).getLastD 0 * (terms i).dropLast.getLastD 0
    let S := (Finset.range (16^d)).filter (fun i => P i < 256^d)
    ∃ l : ℕ → ℕ, l d = 0 ∧
      (∀ j < d, l j = l (j+1) ∨ l j = l (j+1)+1) ∧
      let F := fun j : ℕ =>
        (S.filter (fun i => IsFibbinary ((P i / 256^(l j)) % 256^j))).card
      (∑ j ∈ Finset.range d, 8^j * (F j - 8 * F (j+1))) ≤ C * 8^d

lemma budget (F : ℕ → ℕ) (d : ℕ) :
    F 0 ≤ 8^d * F d + ∑ j ∈ Finset.range d, 8^j * (F j - 8 * F (j+1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : F d ≤ 8 * F (d+1) + (F d - 8 * F (d+1)) := by omega
    have w := Nat.mul_le_mul_left (8^d) h
    rw [Nat.mul_add, ← Nat.mul_assoc] at w
    rw [Finset.sum_range_succ, pow_succ 8 d]
    omega

/-- A finite certificate valid for any sample and any byte order.
In particular it gives more than B hits, before discarding early indices. -/
lemma many (S : Finset ℕ) (P l : ℕ → ℕ) (d C B : ℕ)
    (size : ∀ i ∈ S, P i < 256^d) (last : l d = 0)
    (supply : (B+C) * 8^d < S.card)
    (cost : let F := fun j : ℕ =>
        (S.filter (fun i => IsFibbinary ((P i / 256^(l j)) % 256^j))).card
      (∑ j ∈ Finset.range d, 8^j * (F j - 8 * F (j+1))) ≤ C * 8^d) :
    B < (S.filter (fun i => IsFibbinary (P i))).card := by
  let F := fun j : ℕ =>
    (S.filter (fun i => IsFibbinary ((P i / 256^(l j)) % 256^j))).card
  have init : F 0 = S.card := by
    have hf : IsFibbinary 0 := by unfold IsFibbinary; decide
    simp [F,hf]
  have final_eq : F d = (S.filter (fun i => IsFibbinary (P i))).card := by
    unfold F
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i hi
    rw [last,pow_zero,Nat.div_one,Nat.mod_eq_of_lt (size i hi)]
  have h := budget F d
  rw [init,final_eq] at h
  change (∑ j ∈ Finset.range d, 8^j * (F j - 8 * F (j+1))) ≤ C * 8^d at cost
  by_contra! small
  have w := Nat.mul_le_mul_left (8^d) small
  rw [Nat.add_mul, Nat.mul_comm B] at supply
  omega

theorem main : H1 → H2 → OMA.R_oeis_a266191_R2.H3 := by
  intro supply windows u n hu hn B
  obtain ⟨C, bound⟩ := windows u n hu hn
  obtain ⟨d, big⟩ := supply u n hu hn (B+C)
  obtain ⟨l, last, _, cost⟩ := bound d
  let P := fun i : ℕ => u * (terms i).getLastD 0 * (terms i).dropLast.getLastD 0
  let S := (Finset.range (16^d)).filter (fun i => P i < 256^d)
  have count := many S P l d C B (fun _ hi => (Finset.mem_filter.mp hi).2) last big cost
  by_contra none
  have sub : S.filter (fun i => IsFibbinary (P i)) ⊆ Finset.range B := by
    intro i hi
    apply Finset.mem_range.mpr
    by_contra! late
    exact none ⟨i,late,(Finset.mem_filter.mp hi).2⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_range] at h
  exact (not_le_of_gt count) h

end OMA.R_oeis_a266191_R2_H3_R3
