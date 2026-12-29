module

public import Matching.Complete
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The least row weight in each class

Rows of the same color will have the same neighborhood. A term in
the multinomial expansion can survive only if its exponents are distinct
on each color class. The least possible degree is a sum of triangular
numbers. At that degree the least possible power of X is attained by
exactly one assignment of exponents.
-/

@[expose] public section
namespace BipartiteRank
namespace Layers

open Finset

variable {N : ℕ} {C : Type} [DecidableEq C]

def height (c : Fin N → C) (i : Fin N) :=
  (univ.filter fun j ↦ c j = c i ∧ i < j).card

def level (c : Fin N → C) := ∑ i, height c i
def weight (k : Fin N → ℕ) := ∑ i, i.val * k i

def Separate (c : Fin N → C) (k : Fin N → ℕ) : Prop :=
  ∀ i j, c i = c j → k i = k j → i = j

theorem height_lt (c : Fin N → C) {i j : Fin N} (he : c i = c j) (hlt : i < j) :
    height c j < height c i := by
  apply card_lt_card
  constructor
  · intro k hk
    obtain ⟨hu,hc,h⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hu,hc.trans he.symm,hlt.trans h⟩
  · intro h
    exact lt_irrefl j (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ j,he.symm,hlt⟩))).2.2

theorem separate_height (c : Fin N → C) : Separate c (height c) := by
  intro i j h e
  rcases lt_trichotomy i j with h₁|h₁|h₁
  · exact ((height_lt c h h₁).ne e.symm).elim
  · exact h₁
  · exact ((height_lt c h.symm h₁).ne e).elim

theorem height_bound (c : Fin N → C) (i : Fin N) :
    height c i < (univ.filter fun j ↦ c j = c i).card := by
  apply card_lt_card
  constructor
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.1⟩
  · intro h
    exact lt_irrefl i (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ i,rfl⟩))).2.2

theorem level_bound (c : Fin N → C) : level c ≤ N * (N-1) / 2 := by
  rw [← staircase_sum]
  classical
  calc
    level c ≤ ∑ i : Fin N, ∑ j : Fin N, if i < j then 1 else 0 := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [sum_boole,Nat.cast_id]
      exact card_le_card (fun j h ↦ mem_filter.mpr ⟨mem_univ j,(mem_filter.mp h).2.2⟩)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [sum_boole,Nat.cast_id,← Fin.card_Iio]
      congr 1
      ext i
      simp

def tailSum (k : Fin N → ℕ) (r : ℕ) :=
  ∑ i with r ≤ i.val, k i

theorem tail_le (c : Fin N → C) {k : Fin N → ℕ} (hk : Separate c k) (r : ℕ) :
    tailSum (height c) r ≤ tailSum k r := by
  let s : Finset (Fin N) := univ.filter fun i ↦ r ≤ i.val
  let A (i j : Fin N) : ℕ := if c j = c i ∧ i < j then 1 else 0
  let B (i j : Fin N) : ℕ := if c j = c i ∧ k j < k i then 1 else 0
  have same (i j : Fin N) : A i j + A j i = B i j + B j i := by
    by_cases he : c i = c j
    · by_cases e : i = j
      · subst j
        simp [A,B]
      have hne : k i ≠ k j := fun h ↦ e (hk i j he h)
      simp only [A,B,he,true_and]
      split_ifs <;> omega
    · simp [A,B,he,Ne.symm he]
  have two (f : Fin N → Fin N → ℕ) :
      ∑ i ∈ s, ∑ j ∈ s, (f i j + f j i) = 2 * ∑ i ∈ s, ∑ j ∈ s, f i j := by
    simp_rw [sum_add_distrib]
    rw [two_mul]
    exact congrArg ((_ + ·)) sum_comm
  have sums : (∑ i ∈ s, ∑ j ∈ s, A i j) = ∑ i ∈ s, ∑ j ∈ s, B i j := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [← two,← two]
    exact sum_congr rfl (fun i _ ↦ sum_congr rfl fun j _ ↦ same i j)
  calc
    tailSum (height c) r = ∑ i ∈ s, ∑ j ∈ s, A i j := by
      refine sum_congr rfl fun i hi ↦ ?_
      unfold A height
      rw [sum_boole,Nat.cast_id]
      congr 1
      ext j
      have hv : r ≤ i.val := (mem_filter.mp hi).2
      simp only [s,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨h,e⟩
        exact ⟨hv.trans (Fin.le_def.mp e.le),h,e⟩
      · exact fun h ↦ h.2
    _ = _ := sums
    _ ≤ tailSum k r := by
      refine sum_le_sum fun i _ ↦ ?_
      unfold B
      rw [sum_boole,Nat.cast_id]
      apply le_trans _ (card_range (k i)).le
      apply card_le_card_of_injOn k
      · exact fun j hj ↦ mem_range.mpr (mem_filter.mp hj).2.2
      · intro j hj l hl e
        exact hk j l ((mem_filter.mp hj).2.1.trans (mem_filter.mp hl).2.1.symm) e

theorem level_min (c : Fin N → C) {k : Fin N → ℕ} (hk : Separate c k) :
    level c ≤ ∑ i, k i := by
  simpa [tailSum,level] using tail_le c hk 0

theorem weight_tails (k : Fin N → ℕ) :
    weight k = ∑ i : Fin N, tailSum k (i.val+1) := by
  simp only [tailSum,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_filter,sum_const,smul_eq_mul]
  have h : (univ.filter fun i : Fin N ↦ i.val+1 ≤ j.val) = Iio j := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_Iio,Fin.lt_def,Nat.succ_le_iff]
  rw [h,Fin.card_Iio]

theorem tail_split (k : Fin N → ℕ) (i : Fin N) :
    tailSum k i.val = k i + tailSum k (i.val+1) := by
  have h : (univ.filter fun j : Fin N ↦ i.val ≤ j.val) =
      insert i (univ.filter fun j : Fin N ↦ i.val+1 ≤ j.val) := by
    ext j
    simp only [mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff]
    omega
  rw [tailSum,h,sum_insert (by simp),tailSum]

theorem unique (c : Fin N → C) {k : Fin N → ℕ} (hk : Separate c k)
    (hd : (∑ i, k i) = level c) (hw : weight (height c) = weight k) : k = height c := by
  rw [weight_tails,weight_tails] at hw
  have tails := (sum_eq_sum_iff_of_le (fun i _ ↦ tail_le c hk (i.val+1))).mp hw
  have eq (r : ℕ) (hr : r ≤ N) : tailSum (height c) r = tailSum k r := by
    cases r with
    | zero => simpa [tailSum,level] using hd.symm
    | succ r => exact tails ⟨r,hr⟩ (mem_univ _)
  funext i
  have h := eq i.val i.isLt.le
  rw [tail_split,tail_split,eq _ i.isLt] at h
  exact (Nat.add_right_cancel h).symm

end Layers
end BipartiteRank
