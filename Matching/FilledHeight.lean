module

public import Matching.FilledPowers

/-!
# The smallest second weight at equality
-/

@[expose] public section
noncomputable section
open Finset
namespace BipartiteRank.Filled

open Layers
variable {N q : ℕ} {E : Fin N → Fin N → Prop} [DecidableRel E]
variable {R C U B : Finset (Fin N)} {k : Fin N → ℕ}

def powers (B : Finset (Fin N)) (i : Fin N) :=
  if i ∈ B then 0 else (tail Bᶜ i.val).card

theorem powers_pos {i : Fin N} (h : i ∈ Bᶜ) : 0 < powers B i := by
  rw [powers,ite_eq_right (mem_compl.mp h)]
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨h,le_rfl⟩⟩

theorem powers_anti {i j : Fin N} (hi : i ∈ Bᶜ) (hj : j ∈ Bᶜ) (lt : i < j) :
    powers B j < powers B i := by
  rw [powers,powers,ite_eq_right (mem_compl.mp hi),ite_eq_right (mem_compl.mp hj)]
  have lt' := Fin.lt_def.mp lt
  apply card_lt_card
  constructor
  · intro l hl
    exact mem_filter.mpr ⟨(mem_filter.mp hl).1,lt'.le.trans (mem_filter.mp hl).2⟩
  · intro sub
    exact lt'.not_ge (mem_filter.mp (sub (mem_filter.mpr ⟨hi,le_rfl⟩))).2

theorem sum_sizes (T : Finset (Fin N)) :
    (∑ i ∈ T, (tail T i.val).card) = (T.card+1).choose 2 := by
  induction T using Finset.induction_on_min with
  | empty => simp
  | insert a s hs ih =>
    have ha : a ∉ s := fun h ↦ lt_irrefl _ (hs a h)
    have h1 : tail (insert a s) a.val = insert a s := by
      refine filter_true_of_mem fun i hi ↦ ?_
      rcases mem_insert.mp hi with rfl | h
      · exact le_rfl
      exact (Fin.lt_def.mp (hs i h)).le
    rw [sum_insert ha,h1,card_insert_of_notMem ha,triangle (s.card+1),← ih]
    refine congrArg (_ + ·) (sum_congr rfl fun i hi ↦ ?_)
    have hl : ¬ i ≤ a := (hs i hi).not_ge
    simp [tail,filter_insert,hl]

theorem powers_tail (B : Finset (Fin N)) (r : ℕ) :
    tailSum (powers B) r = ((tail Bᶜ r).card+1).choose 2 := by
  rw [← sum_sizes]
  calc
    tailSum (powers B) r = ∑ i ∈ tail Bᶜ r, powers B i := by
      symm
      refine sum_subset (tail_mono (subset_univ _) r) fun i hi h ↦ ?_
      have hB : i ∈ B := by
        by_contra h'
        exact h (mem_filter.mpr ⟨mem_compl.mpr h',(mem_filter.mp hi).2⟩)
      simp [powers,hB]
    _ = _ := by
      refine sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hi,hr⟩ := mem_filter.mp hi
      rw [powers,ite_eq_right (mem_compl.mp hi)]
      congr 1
      ext j
      simp only [tail,mem_filter]
      exact ⟨fun ⟨h,l⟩ ↦ ⟨⟨h,hr.trans l⟩,l⟩,fun ⟨⟨h,_⟩,l⟩ ↦ ⟨h,l⟩⟩

theorem powers_total (bs : BasisRows (adjacency E) B) (h : (adjacency E).rank + q = N+1) :
    (∑ i, powers B i) = q.choose 2 := by
  have hc : Bᶜ.card+1 = q := by
    have := bs.size
    have := compl_count B
    omega
  simpa [tailSum,tail,hc] using powers_tail B 0

theorem tail_partition (T : Finset (Fin N)) (r : ℕ) :
    (tail Tᶜ r).card + (tail T r).card = (tail (univ : Finset (Fin N)) r).card := by
  have h : tail Tᶜ r = tail univ r \ tail T r := by
    ext i
    simp only [tail,mem_compl,mem_sdiff,mem_filter,mem_univ,true_and]
    tauto
  rw [h,card_sdiff_add_card_eq_card (tail_mono (subset_univ _) r)]

theorem powers_min (bs : BasisRows (adjacency E) B)
    (hf : LinearIndepOn ℚ (adjacency E).row (zeros k))
    (h : Set.InjOn k (↑((zeros k)ᶜ) : Set _)) (r : ℕ) :
    tailSum (powers B) r ≤ tailSum k r := by
  have sz : (tail Bᶜ r).card ≤ (tail (zeros k)ᶜ r).card := by
    have := tail_partition B r
    have := tail_partition (zeros k) r
    have := bs.dominates hf r
    omega
  have sub : tail (zeros k)ᶜ r ⊆ (zeros k)ᶜ := filter_subset _ _
  rw [powers_tail]
  refine (Nat.choose_le_choose _ (Nat.add_le_add_right sz 1)).trans
    ((positive_sum sub (h.mono sub)).trans ?_)
  exact sum_le_sum_of_subset (tail_mono (subset_univ _) r)

/-- Among the assignments surviving in degree q choose 2, the least
weight is unique as soon as the greedy assignment survives. -/
theorem Block.unique (b : Block E R C q) (bs : BasisRows (adjacency E) B)
    (h : (adjacency E).rank + q = N+1) {S : Type*} [CommRing S] {y : S}
    (hn : (matrix E y k).det ≠ 0) (hd : (∑ i, k i) = q.choose 2)
    (hw : weight (powers B) = weight k) : k = powers B := by
  rw [weight_tails,weight_tails] at hw
  have ht := powers_min bs (free_zeros hn) (b.exact_powers hn hd)
  have tails := (sum_eq_sum_iff_of_le (fun i _ ↦ ht (i.val+1))).mp hw
  have eq (r : ℕ) (hr : r ≤ N) : tailSum (powers B) r = tailSum k r := by
    cases r with
    | zero => simpa [tailSum] using (powers_total bs h).trans hd.symm
    | succ r => exact tails ⟨r,hr⟩ (mem_univ _)
  funext i
  have he := eq i.val i.isLt.le
  rw [tail_split,tail_split,eq _ i.isLt] at he
  exact (Nat.add_right_cancel he).symm

end BipartiteRank.Filled
