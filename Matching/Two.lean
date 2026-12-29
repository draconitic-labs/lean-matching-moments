module

public import Matching.Shift
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# At most two usable edges per row

Only edges occurring in perfect matchings matter. For this class the
rank is at most half the number of rows, rounded down. In particular the
bound applies to an arbitrary disjoint family of alternating cycles,
even with additional edges that belong to no perfect matching.
-/

@[expose] public section
noncomputable section
open Finset Polynomial

namespace BipartiteRank

namespace Shift

variable {N : ℕ} (E : Fin N → Fin N → Prop) [DecidableRel E] (π : Perm N)

/-- At most one other permitted destination in each row. -/
def Few : Prop :=
  ∀ i j k, E i j → E i k → j ≠ π i → k ≠ π i → j = k

private def index (i j : Fin N) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i.val + Finsupp.single 1 j.val

private theorem index_eq {i j k l : Fin N} :
    index i j = index k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    exact ⟨Fin.ext (by simpa [index] using DFunLike.congr_fun h 0),
      Fin.ext (by simpa [index] using DFunLike.congr_fun h 1)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Count copies of the monomials on the reference matching. -/
private def score (z : Poly) : ℤ := ∑ i, z.coeff (index i (π i))

private theorem score_weight (i j : Fin N) :
    score π (weight i j) = if j = π i then 1 else 0 := by
  have h (k : Fin N) : (weight i j).coeff (index k (π k)) =
      if i = k ∧ j = π k then 1 else 0 := by
    simp only [weight, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.coeff_monomial, one_mul]
    change (if index i j = index k (π k) then 1 else 0) = _
    simp only [index_eq]
  rw [score,sum_eq_single_of_mem i (mem_univ _)]
  · simp [h]
  · intro k _ hk
    simp [h,Ne.symm hk]

private theorem score_gain (z : Poly) (i j : Fin N) (hne : j ≠ π i) :
    score π (z + (weight i (π i) - weight i j)) = score π z + 1 := by
  have h : ∀ a b c : Poly, score π (a + (b - c)) =
      score π a + (score π b - score π c) := by
    intro a b c
    simp only [score, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub, sum_add_distrib,
      sum_sub_distrib]
  simp [h,score_weight,hne]

private theorem affine (p : Polynomial Poly) (hp : p.natDegree ≤ 1) (a : Poly) :
    (p.comp (X + C a)).coeff 1 = p.coeff 1 ∧
    (p.comp (X + C a)).coeff 0 = p.coeff 0 + p.coeff 1 * a := by
  have h : p = C (p.coeff 0) + C (p.coeff 1) * X := by
    simpa [sum_range_succ] using p.as_sum_range_C_mul_X_pow' (n := 2) (by omega)
  have hc : p.comp (X + C a) = C (p.coeff 0) + C (p.coeff 1) * (X + C a) := by
    conv_lhs => rw [h]
    rw [add_comp, C_comp, mul_comp, C_comp, X_comp]
  simp [hc, coeff_C_mul, coeff_X, coeff_C]

private def slope (P : Fin N → Polynomial Poly) (j : Fin N) := (P j).coeff 1
private def base (P : Fin N → Polynomial Poly) (j : Fin N) :=
  (P j).coeff 0 * slope P j

private theorem move (hp : IsPerfectMatching E π) (few : Few E π)
    (S : Finset (Fin N)) (P : Fin N → Polynomial Poly)
    (hd : ∀ j, (P j).natDegree ≤ 1)
    (hrow : ∀ i ∈ S, (∑ j : Fin N with E i j,
      (P j).comp (X + C (weight i j))) = 0)
    (i : Fin N) (hi : i ∈ S) (hz : slope P (π i) ≠ 0) :
    ∃ j ≠ π i, slope P j ^ 2 = slope P (π i) ^ 2 ∧
      base P j = base P (π i) + slope P (π i) ^ 2 * (weight i (π i) - weight i j) := by
  have hr := hrow i hi
  have hm : π i ∈ univ.filter (E i) := mem_filter.mpr ⟨mem_univ _,hp i⟩
  have ex : ∃ j, E i j ∧ j ≠ π i := by
    by_contra! hn
    rw [sum_eq_single_of_mem _ hm (fun k hk hk' ↦ (hk' (hn k (mem_filter.mp hk).2)).elim),
      comp_X_add_C_eq_zero_iff] at hr
    exact hz (by simp [slope,hr])
  obtain ⟨j,hj,hne⟩ := ex
  have hj' : j ∈ univ.filter (E i) := mem_filter.mpr ⟨mem_univ _,hj⟩
  rw [sum_eq_add_of_mem (π i) j hm hj' hne.symm] at hr
  · have a := affine (P (π i)) (hd _) (weight i (π i))
    have b := affine (P j) (hd _) (weight i j)
    have u := congrArg (fun q : Polynomial Poly ↦ q.coeff 1) hr
    have v := congrArg (fun q : Polynomial Poly ↦ q.coeff 0) hr
    simp only [coeff_add, coeff_zero, a.1,b.1,a.2,b.2] at u v
    have q : (P j).coeff 1 = -(P (π i)).coeff 1 := eq_neg_of_add_eq_zero_right u
    rw [q] at v
    have t := eq_neg_of_add_eq_zero_right v
    have t' := eq_sub_of_add_eq t
    refine ⟨j,hne,?_,?_⟩
    · simp [slope,q]
    · unfold base slope
      rw [q,t']
      ring
  · intro k hk hh
    exact (hh.2 (few i k j (mem_filter.mp hk).2 hj hh.1 hne)).elim


/-- Each possible move on an affine solution increases the matching
score of its normalized intercept by exactly one. A finite nonempty
set of moves cannot have this property. -/
theorem affine_regular (hp : IsPerfectMatching E π) (few : Few E π)
    (S : Finset (Fin N)) : Regular E π S 1 := by
  classical
  intro P hsup hd hrow q
  by_contra hq
  let c := slope P q ^ 2
  have hc : c ≠ 0 := pow_ne_zero 2 hq
  let T := univ.filter (fun j ↦ slope P j ^ 2 = c ∧
    ∃ z : Poly, base P j = base P q + c * z)
  have hT : T.Nonempty :=
    ⟨q,mem_filter.mpr ⟨mem_univ _,rfl,0,by simp⟩⟩
  have hw : ∀ j ∈ T, ∃ z : Poly, base P j = base P q + c * z :=
    fun j hj ↦ (mem_filter.mp hj).2.2
  choose! z hz using hw
  obtain ⟨j,hj,hmax⟩ := exists_max_image T (fun k ↦ score π (z k)) hT
  have hsq := (mem_filter.mp hj).2.1
  have hj0 : slope P j ≠ 0 := fun he ↦ hc (by rw [← hsq,he];simp)
  have hin : j ∈ S.image π := by
    by_contra ho
    exact hj0 (by simp [slope,hsup j ho])
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hin
  obtain ⟨k,hne,hsq',hk⟩ := move E π hp few S P hd hrow i hi hj0
  have he : base P k = base P q + c * (z (π i) + (weight i (π i) - weight i k)) := by
    rw [hk,hz _ hj,hsq,mul_add,add_assoc]
  have hkt : k ∈ T := mem_filter.mpr ⟨mem_univ _,hsq'.trans hsq,_,he⟩
  have heq := mul_left_cancel₀ hc (add_left_cancel ((hz k hkt).symm.trans he))
  have hle := hmax k hkt
  rw [heq,score_gain π _ _ _ hne] at hle
  omega

private theorem half (hp : IsPerfectMatching E π) (few : Few E π)
    (S : Finset (Fin N)) : Bound E π S (S.card / 2) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with he | ⟨i,hi⟩
  · subst S
    simpa using start E π
  by_cases other : ∃ r ∈ S.erase i, E i (π r)
  · obtain ⟨r,hr,hir⟩ := other
    obtain ⟨hne,hr⟩ := mem_erase.mp hr
    have hi' : i ∈ S.erase r := mem_erase.mpr ⟨hne.symm,hi⟩
    have smaller := ih _ ((erase_ssubset hi').trans (erase_ssubset hr))
    have hno : ∀ k ∈ (S.erase r).erase i, ¬ E i (π k) := by
      intro k hk hek
      obtain ⟨hki,hk⟩ := mem_erase.mp hk
      exact (mem_erase.mp hk).1 (π.injective
        (few i (π k) (π r) hek hir (π.injective.ne hki) (π.injective.ne hne)))
    have h1 := insert_forced E π _ i (notMem_erase i _) (hp i) hno smaller
    rw [insert_erase hi'] at h1
    have h2 := insert_row E π (S.erase r) r (notMem_erase r _)
      (affine_regular E π hp few _) h1
    have hs := card_pos.mpr ⟨i,hi'⟩
    rw [insert_erase hr, card_erase_of_mem hi', card_erase_of_mem hr] at h2
    rw [card_erase_of_mem hr] at hs
    rw [show S.card / 2 = (S.card - 1 - 1) / 2 + 1 by omega]
    exact h2
  · have hno : ∀ k ∈ S.erase i, ¬ E i (π k) :=
      fun k hk he ↦ other ⟨k,hk,he⟩
    have h := insert_forced E π _ i (notMem_erase i _) (hp i) hno
      (ih _ (erase_ssubset hi))
    rw [insert_erase hi, card_erase_of_mem hi] at h
    obtain ⟨d,hd,hn⟩ := h
    exact ⟨d,by omega,hn⟩

theorem half_of_few (hp : IsPerfectMatching E π) (few : Few E π) :
    rank E ≤ ((N / 2 : ℕ) : ℕ∞) := by
  have h := half E π hp few univ
  rw [card_univ, Fintype.card_fin] at h
  exact finish E π h

end Shift


variable {N : ℕ} (E : Fin N → Fin N → Prop) [DecidableRel E]

/-- Only count destinations actually used by perfect matchings. -/
theorem rank_le_half_of_two
    (pm : ∃ π, IsPerfectMatching E π)
    (few : ∀ i, ((matchings E).image (fun σ ↦ σ i)).card ≤ 2) :
    rank E ≤ ((N / 2 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨π,hp⟩ := pm
  let A := fun i ↦ (matchings E).image (fun σ ↦ σ i)
  let F := fun i j ↦ j ∈ A i
  have hp' : IsPerfectMatching F π :=
    fun i ↦ mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hp⟩)
  have same : matchings F = matchings E := by
    ext σ
    constructor
    · intro h
      refine mem_filter.mpr ⟨mem_univ _,fun i ↦ ?_⟩
      have hi : σ i ∈ A i := (mem_filter.mp h).2 i
      obtain ⟨τ,hτ,he⟩ := mem_image.mp hi
      rw [← he]
      exact (mem_filter.mp hτ).2 i
    · intro h
      exact mem_filter.mpr ⟨mem_univ _,fun i ↦ mem_image_of_mem _ h⟩
  have f : Shift.Few F π := by
    intro i j k hj hk hji hki
    have h : ((A i).erase (π i)).card ≤ 1 := by
      rw [card_erase_of_mem (show π i ∈ A i from hp' i)]
      have hle : (A i).card ≤ 2 := few i
      omega
    exact card_le_one.mp h _ (mem_erase.mpr ⟨hji,hj⟩) _ (mem_erase.mpr ⟨hki,hk⟩)
  have he : rank F = rank E := by simp only [rank,g,same]
  exact he ▸ Shift.half_of_few F π hp' f

end BipartiteRank
