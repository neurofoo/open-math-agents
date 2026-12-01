import Std

/-! A component bound for the finite searches in Erdős problem 1052.
The hypotheses are the integer product equation and a lower bound on each
remaining component. No primality assumptions are needed for this estimate. -/
namespace UnitaryFixedExponent

def successors : List Nat → Nat
  | [] => 1
  | q :: qs => (q+1) * successors qs

def deficit : List Nat → Nat
  | [] => 0
  | q :: qs => successors qs + q * deficit qs

theorem product_split (qs : List Nat) : qs.prod + deficit qs = successors qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.prod_cons, deficit, successors]
    rw [Nat.add_mul, Nat.one_mul, ← ih]
    grind

theorem scaled_deficit (x : Nat) (qs : List Nat) (lower : ∀ q ∈ qs, x ≤ q) :
    (x+1) * deficit qs ≤ qs.length * successors qs := by
  induction qs with
  | nil => simp [deficit]
  | cons q qs ih =>
    have hq := lower q (List.mem_cons_self ..)
    have ht := ih (fun r hr => lower r (List.mem_cons_of_mem q hr))
    have h1 := Nat.mul_le_mul_right (successors qs) (Nat.add_le_add_right hq 1)
    have h2 := Nat.mul_le_mul_left q ht
    simp only [deficit, successors, List.length_cons, Nat.mul_add]
    calc
      _ ≤ (q+1) * successors qs + q * (qs.length * successors qs) := by
        apply Nat.add_le_add h1
        simpa [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using h2
      _ ≤ _ := by
        have := Nat.zero_le (qs.length * successors qs)
        grind

/-- If every remaining component is at least x, its minimum satisfies
(x+1)(u-v) ≤ length*u in the reduced or unreduced residual equation. -/
theorem minimum_bound {u v x : Nat} {qs : List Nat} (positive : 0 < qs.prod)
    (lower : ∀ q ∈ qs, x ≤ q)
    (balance : u * qs.prod = v * successors qs) :
    (x+1) * (u-v) ≤ qs.length*u := by
  have split := product_split qs
  have gap : (u-v)*qs.prod = v*deficit qs := by
    calc
      (u-v)*qs.prod = u*qs.prod - v*qs.prod := by rw [Nat.sub_mul]
      _ = v*(qs.prod + deficit qs) - v*qs.prod := by rw [split, balance]
      _ = v*deficit qs := by rw [Nat.mul_add]; omega
  have h := Nat.mul_le_mul_left v (scaled_deficit x qs lower)
  exact Nat.le_of_mul_le_mul_right (c := qs.prod) (by
    calc
      ((x+1)*(u-v))*qs.prod = v*((x+1)*deficit qs) := by
        rw [Nat.mul_assoc, gap]; ac_rfl
      _ ≤ v*(qs.length*successors qs) := h
      _ = (qs.length*u)*qs.prod := by
        calc
          _ = qs.length*(v*successors qs) := by ac_rfl
          _ = _ := by rw [← balance]; ac_rfl) positive

/-- A sorted tail of length at most b has minimum strictly below b*u. This
bound is sufficient even when the next reduced denominator is unknown. -/
theorem minimum_lt {u v x b : Nat} {qs : List Nat} (positive : 0 < qs.prod)
    (ordered : v < u) (lower : ∀ q ∈ qs, x ≤ q) (len : qs.length ≤ b)
    (balance : u * qs.prod = v * successors qs) : x < b*u := by
  have bound := minimum_bound positive lower balance
  have gap : 1 ≤ u-v := by omega
  have mul := Nat.mul_le_mul_left (x+1) gap
  have sizes := Nat.mul_le_mul_right u len
  simp only [Nat.mul_one] at mul
  omega

/-- After using a component at most h, cancellation gives a new numerator at
most u*h. Combining this with the minimum bound gives one look-ahead step. -/
theorem next_minimum_lt {u u' v' q h x b : Nat} {qs : List Nat}
    (component_bound : q ≤ h) (reduced : u' ≤ u*q)
    (positive : 0 < qs.prod) (ordered : v' < u')
    (lower : ∀ r ∈ qs, x ≤ r) (len : qs.length ≤ b)
    (balance : u' * qs.prod = v' * successors qs) : x < b*(u*h) := by
  have step := Nat.le_trans reduced (Nat.mul_le_mul_left u component_bound)
  exact Nat.lt_of_lt_of_le (minimum_lt positive ordered lower len balance)
    (Nat.mul_le_mul_left b step)

/-- A bound depending only on the number of factors and the numerator of
the initial rational. The recursion uses unreduced intermediate fractions. -/
def productBound : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, m => ((k+1)*m) * productBound k (m*((k+1)*m))

private theorem bound_pos (k m : Nat) (hm : 0 < m) : 0 < productBound k m := by
  induction k generalizing m with
  | zero => simp [productBound]
  | succ k ih =>
    have ht := Nat.mul_pos (Nat.zero_lt_succ k) hm
    exact Nat.mul_pos ht (ih _ (Nat.mul_pos hm ht))

private theorem prod_pos {qs : List Nat} (pos : ∀ q ∈ qs, 0 < q) : 0 < qs.prod := by
  induction qs with
  | nil => decide
  | cons q qs ih =>
    exact Nat.mul_pos (pos q (List.mem_cons_self ..))
      (ih (fun r h => pos r (List.mem_cons_of_mem q h)))

private theorem successors_pos (qs : List Nat) : 0 < successors qs := by
  induction qs with
  | nil => decide
  | cons q qs ih => exact Nat.mul_pos (Nat.zero_lt_succ q) ih

theorem product_le_bound {k m u v : Nat} {qs : List Nat}
    (num : u ≤ m) (um : 0 < u) (den : 0 < v)
    (pos : ∀ q ∈ qs, 0 < q) (sorted : qs.Pairwise (· ≤ ·))
    (len : qs.length ≤ k) (balance : u*qs.prod = v*successors qs) :
    qs.prod ≤ productBound k m := by
  induction k generalizing m u v qs with
  | zero => cases qs <;> simp_all [productBound]
  | succ k ih =>
    cases qs with
    | nil => exact bound_pos (k+1) m (Nat.lt_of_lt_of_le um num)
    | cons q qs =>
      obtain ⟨hmin, hsort⟩ := List.pairwise_cons.mp sorted
      have lower : ∀ r ∈ q :: qs, q ≤ r := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact Nat.le_refl _
        · exact hmin _ hr
      have gap : 0 < deficit (q :: qs) := by
        exact Nat.add_pos_left (successors_pos qs) _
      have strict : (q :: qs).prod < successors (q :: qs) := by
        have := product_split (q :: qs)
        omega
      have lt : v < u := Nat.lt_of_mul_lt_mul_right
        (balance ▸ Nat.mul_lt_mul_of_pos_left strict den : v*(q :: qs).prod < u*(q :: qs).prod)
      have hq : q ≤ (k+1)*m := Nat.le_trans
        (Nat.le_of_lt (minimum_lt (prod_pos pos) lt lower len balance)) (Nat.mul_le_mul_left _ num)
      have qpos := pos q (List.mem_cons_self ..)
      have rest : (u*q)*qs.prod = (v*(q+1))*successors qs := by
        simpa [successors, Nat.mul_assoc] using balance
      have tail := ih (Nat.mul_le_mul num hq) (Nat.mul_pos um qpos)
        (Nat.mul_pos den (Nat.zero_lt_succ q)) (fun r hr => pos r (List.mem_cons_of_mem q hr))
        hsort (by simpa using len) rest
      exact Nat.mul_le_mul hq tail

private theorem odd_prod {qs : List Nat} (odd : ∀ q ∈ qs, q % 2 = 1) :
    qs.prod % 2 = 1 := by
  induction qs with
  | nil => decide
  | cons q qs ih =>
    have head := odd q (List.mem_cons_self ..)
    have tail := ih (fun r hr => odd r (List.mem_cons_of_mem q hr))
    rw [List.prod_cons, Nat.mul_mod, head, tail]

private theorem two_pow_length_dvd {qs : List Nat} (odd : ∀ q ∈ qs, q % 2 = 1) :
    2^qs.length ∣ successors qs := by
  induction qs with
  | nil => exact Nat.dvd_refl 1
  | cons q qs ih =>
    have head := odd q (List.mem_cons_self ..)
    have ev : 2 ∣ q+1 := ⟨(q+1)/2, by omega⟩
    have tail := ih (fun r hr => odd r (List.mem_cons_of_mem q hr))
    simpa [successors, Nat.pow_succ, Nat.mul_comm] using Nat.mul_dvd_mul ev tail

theorem odd_component_count {a : Nat} {qs : List Nat}
    (odd : ∀ q ∈ qs, q % 2 = 1)
    (balance : 2^(a+1)*qs.prod = (2^a+1)*successors qs) : qs.length ≤ a+1 := by
  apply Classical.byContradiction
  intro too_many
  have first := Nat.pow_dvd_pow 2 (show a+2 ≤ qs.length by omega)
  have div := Nat.dvd_trans first (two_pow_length_dvd odd)
  have total := Nat.dvd_mul_left_of_dvd div (2^a+1)
  rw [← balance, show a+2 = (a+1)+1 by omega, Nat.pow_succ] at total
  have even := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0 < 2)) total
  have := Nat.mod_eq_zero_of_dvd even
  have := odd_prod odd
  omega

/-- An explicit upper bound for every sorted odd-component solution with a
given binary component. It holds for arbitrary positive odd integers. -/
theorem sorted_fixed_exponent_bound {a : Nat} {qs : List Nat}
    (odd : ∀ q ∈ qs, q % 2 = 1) (sorted : qs.Pairwise (· ≤ ·))
    (balance : 2^(a+1)*qs.prod = (2^a+1)*successors qs) :
    2^a*qs.prod ≤ 2^a * productBound (a+1) (2^(a+1)) := by
  apply Nat.mul_le_mul_left
  apply product_le_bound (Nat.le_refl _) (Nat.pow_pos (by decide)) (Nat.zero_lt_succ _)
    _ sorted (odd_component_count odd balance) balance
  intro q hq
  have := odd q hq
  omega

private theorem perm_products {xs ys : List Nat} (h : xs.Perm ys) :
    xs.prod = ys.prod ∧ successors xs = successors ys := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons a _ ih => simp [successors, ih.1, ih.2]
  | swap a b l => simp [successors, Nat.mul_left_comm]
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩

/-- For a fixed binary exponent a, every solution to the odd-component
product equation lies in the explicit interval given on the right. -/
theorem fixed_exponent_bound {a : Nat} {qs : List Nat}
    (odd : ∀ q ∈ qs, q % 2 = 1)
    (balance : 2^(a+1)*qs.prod = (2^a+1)*successors qs) :
    2^a*qs.prod ≤ 2^a * productBound (a+1) (2^(a+1)) := by
  let leq := fun x y : Nat => decide (x ≤ y)
  let ys := qs.mergeSort leq
  have perm : ys.Perm qs := List.mergeSort_perm qs leq
  have trans : ∀ x y z, leq x y = true → leq y z = true → leq x z = true := by
    simp only [leq, decide_eq_true_eq]
    exact fun x y z => Nat.le_trans
  have total : ∀ x y, (leq x y || leq y x) = true := by
    intro x y
    simp [leq]
    omega
  have sorted : ys.Pairwise (· ≤ ·) := by
    simpa [leq, ys] using List.pairwise_mergeSort trans total qs
  obtain ⟨hp, hs⟩ := perm_products perm
  have odd' : ∀ q ∈ ys, q % 2 = 1 := fun q h => odd q (perm.mem_iff.mp h)
  have bal : 2^(a+1)*ys.prod = (2^a+1)*successors ys := by
    rwa [hp, hs]
  simpa [hp] using sorted_fixed_exponent_bound odd' sorted bal

/-- The binary component at a=16 forces the factor 65537 in the odd part. -/
theorem fermat_divides_odd_product {qs : List Nat}
    (balance : 2^17*qs.prod = (2^16+1)*successors qs) : 65537 ∣ qs.prod := by
  have h : 65537 ∣ 2^17*qs.prod := ⟨successors qs, balance⟩
  have cop : Nat.gcd 65537 (2^17) = 1 := by decide
  simpa [cop] using (Nat.dvd_gcd_mul_iff_dvd_mul.mpr h)

/-- If e is an odd multiple of j, the successor of x^j divides that of x^e. -/
theorem odd_multiple_successor (x j k : Nat) : x^j+1 ∣ x^(j*(2*k+1))+1 := by
  rw [Nat.pow_mul]
  generalize x^j = y
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    cases y with
    | zero => simp
    | succ z =>
      refine ⟨t + z*(z+1)^(2*k+1), ?_⟩
      rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, Nat.pow_add]
      have square : (z+1)^2 = z*(z+1+1)+1 := by grind
      rw [square]
      grind

end UnitaryFixedExponent
