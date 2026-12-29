module

public import Matching.LayerRank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith

/-!
# Sweeping nested block sums in order of their exponents

At a vanishing sum on a block, two nonzero terms must tie for largest
degree. The smaller of those indices can never again maximize the degree
in a later block that contains this one. The largest index of the support
is never used this way. Hall's condition therefore rules out any nonempty
support for a simultaneous solution.
-/

@[expose] public section
noncomputable section
open Finset Polynomial
namespace BipartiteRank.Layers

variable {N : ℕ}

abbrev Vector (N : ℕ) := Fin N → Polynomial ℤ

def term (v : Vector N) (t : ℕ) (j : Fin N) : Polynomial ℤ := X^(j.val*t) * v j

def score (v : Vector N) (t : ℕ) (j : Fin N) : ℕ := (v j).natDegree + j.val*t

def support (v : Vector N) : Finset (Fin N) := univ.filter fun j ↦ v j ≠ 0

theorem tie {v : Vector N} {t : ℕ} {b : Finset (Fin N)}
    (live : (b ∩ support v).Nonempty) (h : ∑ j ∈ b, term v t j = 0) :
    ∃ p ∈ b ∩ support v, ∃ q ∈ b ∩ support v, p < q ∧ score v t p = score v t q ∧
      ∀ j ∈ b ∩ support v, score v t j ≤ score v t p := by
  obtain ⟨i,hi,top⟩ := exists_max_image _ (score v t) live
  have hdeg (j) (hj : j ∈ support v) : (term v t j).natDegree = score v t j :=
    natDegree_X_pow_mul _ (mem_filter.mp hj).2
  have hne : v i ≠ 0 := (mem_filter.mp (mem_inter.mp hi).2).2
  have another : ∃ j ∈ b ∩ support v, j ≠ i ∧ score v t j = score v t i := by
    by_contra! hn
    have hz := congrArg (fun f : Polynomial ℤ ↦ f.coeff (score v t i)) h
    simp only [finsetSum_coeff,coeff_zero] at hz
    rw [sum_eq_single_of_mem i (mem_inter.mp hi).1] at hz
    · rw [← hdeg i (mem_inter.mp hi).2,coeff_natDegree] at hz
      exact (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ X_ne_zero) hne)) hz
    · intro j hj ne
      by_cases hv : v j = 0
      · simp [term,hv]
      have hj' : j ∈ b ∩ support v :=
        mem_inter.mpr ⟨hj,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
      apply coeff_eq_zero_of_natDegree_lt
      rw [hdeg j (mem_inter.mp hj').2]
      exact lt_of_le_of_ne (top j hj') (hn j hj' ne)
  obtain ⟨j,hj,hji,he⟩ := another
  rcases lt_or_gt_of_ne hji with hl | hl
  · exact ⟨j,hj,i,hi,hl,he,fun l h ↦ (top l h).trans_eq he.symm⟩
  · exact ⟨i,hi,j,hj,hl,he.symm,top⟩

def touched (B : Fin N → Finset (Fin N)) (s : Finset (Fin N)) :=
  univ.filter (fun i ↦ (B i ∩ s).Nonempty)

/-- Distinct blocks at the same level are disjoint. At higher levels a
block that still touches an earlier one must contain all of it. -/
def Coarsens (k : Fin N → ℕ) (B : Fin N → Finset (Fin N)) : Prop :=
  ∀ i j p, i ≠ j → k i ≤ k j → p ∈ B i → p ∈ B j → k i < k j ∧ B i ⊆ B j

theorem sweep (k : Fin N → ℕ) (B : Fin N → Finset (Fin N)) (grow : Coarsens k B)
    (hall : ∀ s, s.card ≤ (touched B s).card)
    (v : Vector N) (h : ∀ i, ∑ j ∈ B i, term v (k i) j = 0) : v = 0 := by
  by_contra hv
  have live : (support v).Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let s := support v
  let a := touched B s
  let z := s.max' live
  have hz : z ∈ s := max'_mem _ _
  have witness (i : Fin N) (hi : i ∈ a) :=
    tie (mem_filter.mp hi).2 (h i)
  choose! p hp q hq hpq ht hmax using witness
  have hit : Set.MapsTo p (a : Set (Fin N)) ↑(s.erase z) := by
    intro i hi
    refine mem_erase.mpr ⟨?_,(mem_inter.mp (hp i hi)).2⟩
    have hm : q i ≤ z := le_max' s _ (mem_inter.mp (hq i hi)).2
    exact (lt_of_lt_of_le (hpq i hi) hm).ne
  have once (i : Fin N) (hi : i ∈ a) (j : Fin N) (hj : j ∈ a) (hlt : k i ≤ k j)
      (he : p i = p j) : i = j := by
    by_contra hn
    have hij : p i ∈ B j := he.symm ▸ (mem_inter.mp (hp j hj)).1
    obtain ⟨hgt,hsub⟩ := grow i j (p i) hn hlt (mem_inter.mp (hp i hi)).1 hij
    have hm := hmax j hj (q i)
      (mem_inter.mpr ⟨hsub (mem_inter.mp (hq i hi)).1,(mem_inter.mp (hq i hi)).2⟩)
    rw [← he] at hm
    have heq := ht i hi
    unfold score at hm heq
    have hv' := Fin.lt_def.mp (hpq i hi)
    nlinarith
  have inj : Set.InjOn p (a : Set (Fin N)) := by
    intro i hi j hj he
    rcases le_total (k i) (k j) with hl|hl
    · exact once i hi j hj hl he
    · exact (once j hj i hi hl he.symm).symm
  exact (card_erase_lt_of_mem hz).not_ge ((hall s).trans (card_le_card_of_injOn p hit inj))

theorem cert_of_sweep (E : Fin N → Fin N → Prop) [DecidableRel E]
    {C : Type} [DecidableEq C] (c : Fin N → C) (B : Fin N → Finset (Fin N))
    (grow : Coarsens (height c) B) (hall : ∀ s, s.card ≤ (touched B s).card)
    (derive : ∀ v : Vector N,
      (∀ i, ∑ j : Fin N, (if E i j then term v (height c i) j else 0) = 0) →
      ∀ i, ∑ j ∈ B i, term v (height c i) j = 0) :
    certificate E c ≠ 0 := by
  intro hz
  obtain ⟨v,hv,hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  apply hv
  apply sweep (height c) B grow hall v
  apply derive
  intro i
  have h := congrFun hm i
  simpa only [Matrix.mulVec,dotProduct,matrix,Matrix.of_apply,ite_mul,zero_mul,term,
    Pi.zero_apply] using h

end BipartiteRank.Layers
