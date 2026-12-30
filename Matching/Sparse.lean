module

public import Matching.Basic
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# A matching-count bound at arbitrary size

If all moments through d vanish, the two signs have equal multiplicity.
If that multiplicity is at most d, Newton's identities force the product
of the values on each side to be the same, even after a common translation.
Translating one matching value to zero then gives a contradiction.
-/

@[expose] public section
noncomputable section
open Finset MvPolynomial
namespace BipartiteRank

section
variable {I J R : Type*} [Fintype I] [Fintype J] [CommRing R] [IsDomain R]

omit [IsDomain R] in
private theorem newton (x : I → R) (k : ℕ) :
    k * eval x (esymm I R k) =
      (-1 : R) ^ (k + 1) * ∑ a ∈ antidiagonal k with a.1 < k,
        (-1 : R) ^ a.1 * eval x (esymm I R a.1) * ∑ i, x i ^ a.2 := by
  simpa only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, psum, eval_X] using
    congrArg (eval x) (mul_esymm_eq_sum I R k)

private theorem equal_esymm (x : I → R) (y : J → R) {d : ℕ}
    (hchar : ∀ k : ℕ, k ≠ 0 → k ≤ d → (k : R) ≠ 0)
    (h : ∀ m ≤ d, ∑ i, x i ^ m = ∑ j, y j ^ m) (k : ℕ) (hk : k ≤ d) :
    eval x (esymm I R k) = eval y (esymm J R k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h0 : k = 0
    · simp [h0]
    apply mul_left_cancel₀ (hchar k h0 hk)
    rw [newton, newton]
    congr 1
    apply sum_congr rfl
    intro a ha
    obtain ⟨h1,h2⟩ := mem_filter.mp ha
    have hes := mem_antidiagonal.mp h1
    rw [ih a.1 h2 (le_trans h2.le hk), h a.2 (by omega)]

omit [IsDomain R] in
private theorem top_esymm (x : I → R) :
    eval x (esymm I R (Fintype.card I)) = ∏ i, x i := by
  rw [esymm, ← card_univ, powersetCard_self, sum_singleton, map_prod]
  simp

/-- Newton's argument works whenever every positive index through d
is nonzero in the coefficient domain. -/
theorem translated_products_of_cast (x : I → R) (y : J → R) (u : R) {d : ℕ}
    (hchar : ∀ k : ℕ, k ≠ 0 → k ≤ d → (k : R) ≠ 0)
    (h : ∀ m ≤ d, ∑ i, x i ^ m = ∑ j, y j ^ m)
    (hx : Fintype.card I ≤ d) (he : Fintype.card I = Fintype.card J) :
    ∏ i, (x i + u) = ∏ j, (y j + u) := by
  have hs (m : ℕ) (hm : m ≤ d) : ∑ i, (x i + u) ^ m = ∑ j, (y j + u) ^ m := by
    simp_rw [add_pow]
    rw [sum_comm, sum_comm (s := (univ : Finset J))]
    apply sum_congr rfl
    intro t ht
    have htd : t ≤ d := by have := mem_range.mp ht; omega
    simp only [← Finset.sum_mul, h t htd]
  have hh := equal_esymm (fun i ↦ x i + u) (fun j ↦ y j + u) hchar hs _ hx
  rwa [top_esymm, he, top_esymm] at hh

theorem translated_products [CharZero R] (x : I → R) (y : J → R) (u : R) {d : ℕ}
    (h : ∀ m ≤ d, ∑ i, x i ^ m = ∑ j, y j ^ m)
    (hx : Fintype.card I ≤ d) (he : Fintype.card I = Fintype.card J) :
    ∏ i, (x i + u) = ∏ j, (y j + u) := by
  exact translated_products_of_cast x y u (fun _ hk _ ↦ Nat.cast_ne_zero.mpr hk) h hx he

end

variable {N : ℕ}

private def deg (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

private theorem deg_eq {i j k l : ℕ} :
    deg i j = deg k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    exact ⟨by simpa [deg] using DFunLike.congr_fun h 0,
      by simpa [deg] using DFunLike.congr_fun h 1⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem f_coeff (π : Perm N) (i j : Fin N) :
    (f π).coeff (deg i.val j.val) = if π i = j then 1 else 0 := by
  rw [f, coeff_sum, sum_eq_single i]
  · simp only [X_pow_eq_monomial, monomial_mul_monomial, coeff_monomial, one_mul]
    change (if deg i.val (π i).val = deg i.val j.val then _ else _) = _
    simp [deg_eq, Fin.val_inj]
  · intro k _ hki
    simp only [X_pow_eq_monomial, monomial_mul_monomial, coeff_monomial]
    apply ite_eq_right
    exact fun hk ↦ hki (Fin.ext (deg_eq.mp hk).1)
  · simp

theorem f_injective : Function.Injective (f (N := N)) := by
  intro π ρ h
  apply Equiv.ext
  intro i
  have hh := f_coeff π i (π i)
  rw [h, f_coeff, ite_eq_left rfl] at hh
  by_contra hn
  rw [ite_eq_right (Ne.symm hn)] at hh
  exact zero_ne_one hh

variable (E : Fin N → Fin N → Prop) [DecidableRel E]

private def posSet := (matchings E).filter fun π ↦ Equiv.Perm.sign π = 1
private def negSet := (matchings E).filter fun π ↦ ¬Equiv.Perm.sign π = 1

private theorem sign_split (m : ℕ) (hm : g E m = 0) :
    (∑ π : posSet E, f π.val ^ m) = ∑ π : negSet E, f π.val ^ m := by
  rw [(posSet E).sum_coe_sort (fun π ↦ f π ^ m),
      (negSet E).sum_coe_sort (fun π ↦ f π ^ m)]
  let w (π : Perm N) := (Equiv.Perm.sign π : ℤ) • f π ^ m
  have hs : (∑ π ∈ posSet E, w π) + (∑ π ∈ negSet E, w π) = 0 :=
    (sum_filter_add_sum_filter_not _ (fun π ↦ Equiv.Perm.sign π = 1) w).trans hm
  have hp : (∑ π ∈ posSet E, w π) = ∑ π ∈ posSet E, f π ^ m :=
    sum_congr rfl fun π hπ ↦ by simp [w, (mem_filter.mp hπ).2]
  have hn : (∑ π ∈ negSet E, w π) = -(∑ π ∈ negSet E, f π ^ m) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro π hπ
    have hq := (Int.units_eq_one_or (Equiv.Perm.sign π)).resolve_left (mem_filter.mp hπ).2
    simp [w,hq]
  rwa [hp, hn, ← sub_eq_add_neg, sub_eq_zero] at hs

/-- Any graph with a perfect matching and at most 2d+1 perfect matchings
has a nonzero signed moment in the range 0, ..., d. -/
theorem rank_le_of_count (hpm : ∃ π, IsPerfectMatching E π) {d : ℕ}
    (hcard : (matchings E).card ≤ 2 * d + 1) : rank E ≤ (d : ℕ∞) := by
  apply rank_le_of_contradiction
  intro hz
  have powers := fun m hm ↦ sign_split E m (hz m hm)
  have same : (posSet E).card = (negSet E).card := by
    have h := powers 0 (Nat.zero_le _)
    simpa using h
  have hs : (posSet E).card + (negSet E).card = (matchings E).card :=
    card_filter_add_card_filter_not _
  have hp : 0 < (matchings E).card := by
    obtain ⟨π, hπ⟩ := hpm
    exact card_pos.mpr ⟨π, mem_filter.mpr ⟨mem_univ _, hπ⟩⟩
  obtain ⟨π,hπ⟩ := card_pos.mp (show 0 < (posSet E).card by omega)
  have ht := translated_products (fun i : posSet E ↦ f i.val)
    (fun j : negSet E ↦ f j.val) (-f π) powers (by simp; omega) (by simp [same])
  have h0 : (∏ i : posSet E, (f i.val + -f π)) = 0 :=
    prod_eq_zero (mem_univ (⟨π,hπ⟩ : posSet E)) (add_neg_cancel _)
  rw [h0] at ht
  obtain ⟨j,_,hj⟩ := prod_eq_zero_iff.mp ht.symm
  have he : j.val = π := f_injective (sub_eq_zero.mp (by rwa [sub_eq_add_neg]))
  exact (mem_filter.mp j.property).2 (he.symm ▸ (mem_filter.mp hπ).2)

theorem rank_le_choose_two_of_count (hpm : ∃ π, IsPerfectMatching E π)
    (h : (matchings E).card ≤ N * (N - 1) + 1) :
    rank E ≤ ((N * (N - 1) / 2 : ℕ) : ℕ∞) := by
  apply rank_le_of_count E hpm
  have hs := Finset.sum_range_id_mul_two N
  omega

end BipartiteRank
