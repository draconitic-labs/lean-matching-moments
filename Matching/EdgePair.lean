module

public import Matching.Digits
public import Matching.Sparse
public import Matching.PrimeWindow
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Two prescribed edges

Fix any two edges. If the number of even matchings containing them
differs from the number of odd ones, a moment at most choose N 2
is nonzero. The edges need not be distinct.
-/

@[expose] public section
noncomputable section
open Finset MvPolynomial

namespace BipartiteRank.Digits

variable {N : ℕ}
variable (E : Fin N → Fin N → Prop) [DecidableRel E]

def cell (i j : Fin N) : Index :=
  Finsupp.single 0 i.val + Finsupp.single 1 j.val

theorem cell_eq (i j k l : Fin N) :
    cell i j = cell k l ↔ i = k ∧ j = l := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h0 := congrArg (fun z : Index ↦ z 0) h
  have h1 := congrArg (fun z : Index ↦ z 1) h
  simp [cell] at h0 h1
  exact ⟨Fin.ext h0, Fin.ext h1⟩

theorem cell_coeff (π : Perm N) (i j : Fin N) :
    (f π).coeff (cell i j) = if π i = j then 1 else 0 := by
  unfold f
  rw [coeff_sum, sum_eq_single i]
  · rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial]
    change (monomial (cell i (π i)) ((1:ℤ)*1)).coeff (cell i j) = _
    simp [coeff_monomial, cell_eq]
  · intro k hk h
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial]
    change (monomial (cell k (π k)) ((1:ℤ)*1)).coeff (cell i j) = _
    simp [coeff_monomial, cell_eq, h]
  · simp

def pairCount (i j k l : Fin N) : ℤ :=
  ∑ π ∈ (matchings E).filter (fun π ↦ π i = j ∧ π k = l), (Equiv.Perm.sign π : ℤ)

theorem pairCount_eq (i j k l : Fin N) :
    pairCount E i j k l = correlation E 1 1 (cell i j) (cell k l) := by
  unfold pairCount correlation
  rw [sum_filter]
  apply sum_congr rfl
  intro π _
  rw [pow_one, cell_coeff, cell_coeff]
  split_ifs <;> simp_all

theorem pairCount_le (i j k l : Fin N) :
    (pairCount E i j k l).natAbs ≤ N.factorial := by
  let S := (matchings E).filter (fun π ↦ π i = j ∧ π k = l)
  have h : |pairCount E i j k l| ≤ (N.factorial : ℤ) := by
    calc
      _ ≤ ∑ π ∈ S, |(Equiv.Perm.sign π : ℤ)| := abs_sum_le_sum_abs _ _
      _ = (S.card : ℤ) := by simp
      _ ≤ _ := by
        have H := Finset.card_le_univ S
        simp only [Perm, Fintype.card_perm, Fintype.card_fin] at H
        exact_mod_cast H
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

theorem balanced_count (i j k l : Fin N) (h : g E 1 = 0) :
    2 * (pairCount E i j k l).natAbs * N ≤ N.factorial := by
  let S := (matchings E).filter fun π ↦ π i = j
  let T := S.filter fun π ↦ π k = l
  let U := S.filter fun π ↦ π k ≠ l
  let w := fun π : Perm N ↦ (Equiv.Perm.sign π : ℤ)
  have hs : ∑ π ∈ S, w π = 0 := by
    have h0 := congrArg (fun P : Poly ↦ P.coeff (cell i j)) h
    simp only [g, coeff_sum, coeff_smul, pow_one, cell_coeff, show (0:Poly).coeff (cell i j) = 0 from rfl] at h0
    unfold S w
    rw [sum_filter]
    simpa only [zsmul_eq_mul, Int.cast_id, mul_ite, mul_one, mul_zero] using h0
  have ht : ∑ π ∈ T, w π = pairCount E i j k l := by
    simp only [T, S, w, Finset.filter_filter, pairCount]
  have hu : ∑ π ∈ U, w π = -pairCount E i j k l := by
    have he : (∑ π ∈ T, w π) + (∑ π ∈ U, w π) = 0 :=
      (sum_filter_add_sum_filter_not S (fun π ↦ π k = l) w).trans hs
    omega
  have bound (V : Finset (Perm N)) : |∑ π ∈ V, w π| ≤ (V.card : ℤ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp [w]
  have small : 2 * (pairCount E i j k l).natAbs ≤ S.card := by
    have h1 := bound T
    have h2 := bound U
    rw [ht, Int.abs_eq_natAbs] at h1
    rw [hu, abs_neg, Int.abs_eq_natAbs] at h2
    have hh : T.card + U.card = S.card := card_filter_add_card_filter_not (s:=S) (fun π => π k = l)
    omega
  let move (q : S × Fin N) : Perm N := Equiv.swap j q.2 * q.1.val
  have get (q : S × Fin N) : move q i = q.2 := by
    have hj : q.1.val i = j := (mem_filter.mp q.1.property).2
    simp [move, hj]
  have hinj : Function.Injective move := by
    intro x y hxy
    have h2 : x.2 = y.2 := by rw [←get x, ←get y, hxy]
    apply Prod.ext _ h2
    apply Subtype.ext
    unfold move at hxy
    rw [h2] at hxy
    exact mul_left_cancel hxy
  have ht' := Fintype.card_le_of_injective move hinj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_perm,
    Fintype.card_fin] at ht'
  exact (Nat.mul_le_mul_right N small).trans ht'

private theorem small_window (n c : ℕ) (hn : 4 ≤ n) (hu : n < 6)
    (h : 0 < c) (hb : 2 * c * n ≤ n.factorial) :
    ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p < n.choose 2 ∧ ¬ p ∣ c := by
  interval_cases n
  · refine ⟨5, by decide, by decide, by decide, ?_⟩
    change 2 * c * 4 ≤ 24 at hb
    omega
  · change 2 * c * 5 ≤ 120 at hb
    by_cases hp : 5 ∣ c
    · refine ⟨7, by decide, by decide, by decide, ?_⟩
      omega
    exact ⟨5, by decide, by decide, by decide, hp⟩

theorem pair_rank (i j k l : Fin N) (hne : pairCount E i j k l ≠ 0) :
    rank E ≤ ((N.choose 2 : ℕ) : ℕ∞) := by
  by_cases hn : N < 4
  · apply rank_le_of_count
    · by_contra ha
      push Not at ha
      have he : matchings E = ∅ := by
        ext π
        simp [matchings, ha π]
      exact hne (by simp [pairCount, he])
    · have h := Finset.card_le_univ (matchings E)
      rw [Fintype.card_perm, Fintype.card_fin] at h
      exact h.trans (by interval_cases N <;> decide)
  have hd : 1 ≤ N.choose 2 := (show 1 ≤ Nat.choose 4 2 by decide).trans
    (Nat.choose_le_choose _ (by omega))
  by_cases h : g E 1 = 0
  · have H : ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ p < N.choose 2 ∧
        ¬p ∣ (pairCount E i j k l).natAbs := by
      by_cases hb : 6 ≤ N
      · exact window hb (Int.natAbs_pos.mpr hne) (pairCount_le E i j k l)
      exact small_window _ _ (by omega) (by omega) (Int.natAbs_pos.mpr hne)
        (balanced_count E i j k l h)
    obtain ⟨p,hp,hpn,hpd,hc⟩ := H
    rw [pairCount_eq] at hc
    apply rank_of_prime (a := 1) (b := 1) E (cell i j) (cell k l) hp
    · omega
    · intro r
      have hk := k.isLt
      have hl := l.isLt
      fin_cases r <;> simp [cell] <;> omega
    · omega
    · exact fun he ↦ hc (by simpa using Int.natAbs_dvd_natAbs.mpr he)
  exact rank_le_of_ne E hd h

end BipartiteRank.Digits
