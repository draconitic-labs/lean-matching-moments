module

public import Matching.Binary
public import Matching.Sweep
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A row basis adapted to the suffix filtration
-/

@[expose] public section
noncomputable section
open Finset Module
namespace BipartiteRank.Filled

variable {N : ℕ}

abbrev Row (N : ℕ) := Fin N → ℚ

def rows (f : Fin N → Row N) (s : Finset (Fin N)) :=
  Submodule.span ℚ (f '' (s : Set (Fin N)))

theorem row_mem {f : Fin N → Row N} {s : Finset (Fin N)} {i : Fin N}
    (hi : i ∈ s) : f i ∈ rows f s :=
  Submodule.subset_span ⟨i,hi,rfl⟩

theorem rows_le {f : Fin N → Row N} {s : Finset (Fin N)} {P : Submodule ℚ (Row N)}
    (h : ∀ i ∈ s, f i ∈ P) : rows f s ≤ P := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,hi,rfl⟩
  exact h i hi

theorem rows_mono (f : Fin N → Row N) {s t : Finset (Fin N)}
    (h : s ⊆ t) : rows f s ≤ rows f t :=
  rows_le fun _ hi ↦ row_mem (h hi)

theorem dim_le (f : Fin N → Row N) (s : Finset (Fin N)) :
    finrank ℚ (rows f s) ≤ s.card := by
  rw [rows,Set.image_eq_range,← Fintype.card_coe]
  exact finrank_range_le_card _

theorem dim_eq {f : Fin N → Row N} {s : Finset (Fin N)}
    (h : LinearIndepOn ℚ f s) : finrank ℚ (rows f s) = s.card := by
  rw [rows,Set.image_eq_range,finrank_span_eq_card h]
  exact Fintype.card_coe s

theorem dim_all (A : Matrix (Fin N) (Fin N) ℚ) :
    finrank ℚ (rows A.row univ) = A.rank := by
  rw [Matrix.rank_eq_finrank_span_row,rows,coe_univ,Set.image_univ]

def tail (s : Finset (Fin N)) (r : ℕ) := s.filter fun i ↦ r ≤ i.val

theorem tail_mono {s t : Finset (Fin N)} (h : s ⊆ t) (r : ℕ) :
    tail s r ⊆ tail t r := filter_subset_filter _ h

theorem greedy (f : Fin N → Row N) (s : Finset (Fin N)) :
    ∃ B ⊆ s, LinearIndepOn ℚ f B ∧
      ∀ r, ∀ i ∈ s, r ≤ i.val → f i ∈ rows f (tail B r) := by
  induction s using Finset.induction_on_min with
  | empty => exact ⟨∅,Subset.rfl,by simp [linearIndepOn_empty],by simp⟩
  | insert i s hs ih =>
    obtain ⟨B,hB,hfree,hspan⟩ := ih
    by_cases h : f i ∈ rows f B
    · refine ⟨B,hB.trans (subset_insert _ _),hfree,fun r j hj hr ↦ ?_⟩
      rcases mem_insert.mp hj with rfl|hj
      · apply rows_mono f _ h
        intro l hl
        exact mem_filter.mpr ⟨hl,hr.trans (Fin.lt_def.mp (hs l (hB hl))).le⟩
      exact hspan r j hj hr
    · refine ⟨insert i B,insert_subset_insert i hB,?_,fun r j hj hr ↦ ?_⟩
      · rw [coe_insert]
        exact hfree.insert h
      rcases mem_insert.mp hj with rfl|hj
      · exact row_mem (mem_filter.mpr ⟨mem_insert_self _ _,hr⟩)
      exact rows_mono f (tail_mono (subset_insert _ _) r) (hspan r j hj hr)

/-- The greedy basis achieves the largest possible number of independent
rows on every suffix at once. -/
structure BasisRows (A : Matrix (Fin N) (Fin N) ℚ) (B : Finset (Fin N)) : Prop where
  free : LinearIndepOn ℚ A.row B
  cover : ∀ r, ∀ i : Fin N, r ≤ i.val → A.row i ∈ rows A.row (tail B r)

variable {A : Matrix (Fin N) (Fin N) ℚ} {B : Finset (Fin N)}

theorem exists_basisRows (A : Matrix (Fin N) (Fin N) ℚ) : ∃ B, BasisRows A B := by
  obtain ⟨B,_,h,hs⟩ := greedy A.row univ
  exact ⟨B,h,fun r i ↦ hs r i (mem_univ _)⟩

theorem BasisRows.full (b : BasisRows A B) : rows A.row B = rows A.row univ := by
  refine le_antisymm (rows_mono _ (subset_univ _)) (rows_le fun i _ ↦ ?_)
  simpa [tail] using b.cover 0 i (Nat.zero_le _)

theorem BasisRows.size (b : BasisRows A B) : B.card = A.rank := by
  rw [← dim_eq b.free,b.full,dim_all]

theorem BasisRows.dominates (b : BasisRows A B) {U : Finset (Fin N)}
    (hu : LinearIndepOn ℚ A.row U) (r : ℕ) :
    (tail U r).card ≤ (tail B r).card := by
  have hf : LinearIndepOn ℚ A.row (tail U r) := hu.mono (filter_subset _ _)
  rw [← dim_eq hf]
  refine (Submodule.finrank_mono (rows_le ?_)).trans (dim_le A.row (tail B r))
  exact fun i hi ↦ b.cover r i (mem_filter.mp hi).2

end BipartiteRank.Filled
