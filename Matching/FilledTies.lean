module

public import Matching.FilledKernel
import Mathlib.Tactic.Linarith

/-!
# Repeated ties force many different degrees
-/

@[expose] public section
noncomputable section
open Finset Polynomial
namespace BipartiteRank.Filled

open Layers
variable {N q : ℕ} {E : Fin N → Fin N → Prop} [DecidableRel E]
variable {R C B : Finset (Fin N)} {v : Layers.Vector N}

/-- If a tie at time t is broken at a larger time, no index with
the earlier marked degree can then maximize the score. -/
theorem new_degree {t u : ℕ} {i j l : Fin N} (ht : 0 < t) (hu : t < u)
    (hij : i < j) (he : score v t i = score v t j)
    (h1 : score v t l ≤ score v t i) (h2 : score v u j ≤ score v u l) :
    (v i).natDegree ≠ (v l).natDegree := by
  intro hd
  unfold score at he h1 h2
  have hl : l.val ≤ i.val := by
    by_contra! hn
    have := Nat.mul_lt_mul_of_pos_right hn ht
    omega
  have hge := Nat.mul_le_mul_right u hl
  have hj := Fin.lt_def.mp hij
  nlinarith

theorem many_degrees (hv : v ≠ 0) (hs : Layers.support v ⊆ C)
    (hh : ∀ i ∈ Bᶜ, ∑ j ∈ C, term v (powers B i) j = 0) :
    Bᶜ.card < (degrees v).card := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  have hj' : j ∈ Layers.support v := mem_filter.mpr ⟨mem_univ _,hj⟩
  have hne : (degrees v).Nonempty := ⟨_,mem_image_of_mem _ hj'⟩
  have live : (C ∩ Layers.support v).Nonempty := ⟨j,mem_inter.mpr ⟨hs hj',hj'⟩⟩
  have witness (i : Fin N) (hi : i ∈ Bᶜ) := tie live (hh i hi)
  choose! p hp a ha hpa ht hmax using witness
  let d := (degrees v).min' hne
  let f (i : Fin N) := (v (p i)).natDegree
  have hit : Set.MapsTo f (↑(Bᶜ) : Set _) ↑((degrees v).erase d) := by
    intro i hi
    have hle : d ≤ (v (a i)).natDegree :=
      min'_le _ _ (mem_image_of_mem _ (mem_inter.mp (ha i hi)).2)
    have he := ht i hi
    unfold score at he
    have hl := Nat.mul_lt_mul_of_pos_right (Fin.lt_def.mp (hpa i hi)) (powers_pos hi)
    refine mem_erase.mpr ⟨?_,mem_image_of_mem _ (mem_inter.mp (hp i hi)).2⟩
    unfold f
    omega
  have diff (i : Fin N) (hi : i ∈ Bᶜ) (j : Fin N) (hj : j ∈ Bᶜ) (hlt : j < i) :
      f i ≠ f j :=
    new_degree (powers_pos hi) (powers_anti hj hi hlt) (hpa i hi) (ht i hi)
      (hmax i hi _ (hp j hj)) (hmax j hj _ (ha i hi))
  have inj : Set.InjOn f (↑(Bᶜ) : Set _) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hl|h|hl
    · exact (diff j hj i hi hl he.symm).elim
    · exact h
    exact (diff i hi j hj hl he).elim
  exact (card_le_card_of_injOn f hit inj).trans_lt (card_erase_lt_of_mem (min'_mem _ _))

/-- The discarded rows test the same support at different positive
exponents. A null vector would have too many different degrees. -/
theorem Block.nonsingular (b : Block E R C q) (bs : BasisRows (adjacency E) B)
    (h : (adjacency E).rank + q = N+1) :
    (matrix E (X : Polynomial ℤ) (powers B)).det ≠ 0 := by
  intro hz
  obtain ⟨v,hv,hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hs := b.support_in h bs hm
  have hh (i : Fin N) (hi : i ∈ Bᶜ) : ∑ j ∈ C, term v (powers B i) j = 0 := by
    have eq := congrFun hm i
    simp only [Matrix.mulVec,dotProduct,matrix,Matrix.of_apply,ite_mul,zero_mul,
      Pi.zero_apply] at eq
    rw [← show (∑ j, if E i j then term v (powers B i) j else 0) = 0 from eq]
    refine sum_subset_zero_on_sdiff (subset_univ C) ?_ ?_
    · intro j hj
      have hj' := (mem_sdiff.mp hj).2
      have he : v j = 0 := by
        by_contra hne
        exact hj' (hs (mem_filter.mpr ⟨mem_univ _,hne⟩))
      simp [term,he]
    · intro j hj
      rw [ite_eq_left (b.fill i (b.discard h bs hi) j hj)]
  have := many_degrees hv hs hh
  have := bound_of_kernel bs hm
  have := compl_count B
  have := bs.size
  omega

end BipartiteRank.Filled
