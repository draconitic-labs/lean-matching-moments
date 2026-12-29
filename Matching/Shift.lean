module

public import Matching.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Ring

/-!
# Reduction to a system of polynomial translations

Fix a matching. On any subset of rows allow just their matched columns.
The cofactor polynomials are sums of translated powers in one new
variable Z. A repeated row gives zero by an involution, with no appeal to
power series or to division. This leads to a sufficient condition for
the matching rank bound.
-/

@[expose] public section
noncomputable section
open Finset Polynomial

namespace BipartiteRank.Shift

variable {N : ℕ} (E : Fin N → Fin N → Prop) [DecidableRel E]
variable (π : Perm N)

def weight (i j : Fin N) : Poly :=
  MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ j.val

/-- The highest possible coefficient must vanish in any solution of
the indicated translation equations on the matching subgraph. -/
def Regular (S : Finset (Fin N)) (d : ℕ) : Prop :=
  ∀ P : Fin N → Polynomial Poly,
    (∀ j, j ∉ S.image π → P j = 0) →
    (∀ j, (P j).natDegree ≤ d) →
    (∀ i ∈ S, (∑ j : Fin N with E i j,
      (P j).comp (X + C (weight i j))) = 0) →
    ∀ j, (P j).coeff d = 0

variable (S : Finset (Fin N))

def partialWeight (σ : Perm N) : Poly :=
  ∑ i ∈ S, weight i (σ i)

def closed : Finset (Perm N) :=
  univ.filter fun σ ↦ (∀ i, i ∉ S → σ i = π i) ∧ ∀ i ∈ S, E i (σ i)

private def opened (r : Fin N) : Finset (Perm N) :=
  univ.filter fun σ ↦ (∀ i, i ∉ insert r S → σ i = π i) ∧ ∀ i ∈ S, E i (σ i)

def signed (σ : Perm N) : Poly :=
  ((Equiv.Perm.sign σ : ℤ) : Poly)

def moment (A : Finset (Perm N)) (m : ℕ) : Poly :=
  ∑ σ ∈ A, signed σ * partialWeight S σ ^ m

private def translated (A : Finset (Perm N)) (m : ℕ) : Polynomial Poly :=
  ∑ σ ∈ A, C (signed σ) * (X + C (partialWeight S σ)) ^ m

private theorem coeff_translated (A : Finset (Perm N)) (m k : ℕ) :
    (translated S A m).coeff k = moment S A (m-k) * (m.choose k : Poly) := by
  simp only [translated, moment, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow,
    sum_mul, mul_assoc]

private theorem translated_zero (A : Finset (Perm N)) (m : ℕ)
    (h : ∀ i ≤ m, moment S A i = 0) : translated S A m = 0 := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw [coeff_translated, h _ (Nat.sub_le _ _), zero_mul, coeff_zero]

private def minor (r j : Fin N) : Finset (Perm N) :=
  (opened E π S r).filter (fun σ ↦ σ r = j)

private theorem diag (r : Fin N) (hr : r ∉ S) : minor E π S r (π r) = closed E π S := by
  ext σ
  simp only [minor, opened, closed, mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    refine ⟨fun i hi ↦ ?_, b⟩
    by_cases he : i = r
    · simpa [he] using c
    exact a i (not_or.mpr ⟨he, hi⟩)
  · rintro ⟨a,b⟩
    exact ⟨⟨fun i hi ↦ a i (not_or.mp hi).2, b⟩, a r hr⟩

private theorem support (r j : Fin N) (h : j ∉ (insert r S).image π) :
    minor E π S r j = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun σ hσ ↦ ?_
  simp only [minor, opened, mem_filter, mem_univ, true_and] at hσ
  obtain ⟨i,rfl⟩ := π.surjective j
  have hi : i ∉ insert r S := fun hi ↦ h (mem_image_of_mem π hi)
  have e := σ.injective (hσ.2.trans (hσ.1.1 i hi).symm)
  exact hi (e ▸ mem_insert_self r S)


private def doubled (r i : Fin N) : Finset (Perm N) :=
  (opened E π S r).filter fun σ ↦ E i (σ r)

private def atRow (r i : Fin N) (m : ℕ) (σ : Perm N) : Polynomial Poly :=
  C (signed σ) * (X + C (weight i (σ r) + partialWeight S σ)) ^ m

private theorem expand (r i : Fin N) (m : ℕ) :
    (∑ j : Fin N with E i j,
      (translated S (minor E π S r j) m).comp (X + C (weight i j))) =
    ∑ σ ∈ doubled E π S r i, atRow S r i m σ := by
  have hp : ∀ σ ∈ doubled E π S r i, σ r ∈ univ.filter (E i) :=
    fun σ hs ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2⟩
  rw [← sum_fiberwise_of_maps_to (g := fun σ : Perm N ↦ σ r) hp]
  refine sum_congr rfl fun j hj ↦ ?_
  have setEq : {σ ∈ doubled E π S r i | σ r = j} = minor E π S r j := by
    ext σ
    simp only [doubled, minor, mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1,h.2⟩, fun h ↦ ⟨⟨h.1, h.2.symm ▸ (mem_filter.mp hj).2⟩,h.2⟩⟩
  rw [setEq, translated, Polynomial.sum_comp]
  refine sum_congr rfl fun σ hσ ↦ ?_
  have he : σ r = j := (mem_filter.mp hσ).2
  simp only [atRow, mul_comp, C_comp, pow_comp, add_comp, X_comp,
    he, map_add, add_assoc]

private theorem pivot (r : Fin N) (hr : r ∉ S) (m : ℕ) :
    (∑ σ ∈ doubled E π S r r, atRow S r r m σ) =
      translated (insert r S) (closed E π (insert r S)) m := by
  have h : doubled E π S r r = closed E π (insert r S) := by
    ext σ
    simp only [doubled, opened, closed, mem_filter, mem_univ, true_and,
      forall_mem_insert]
    exact ⟨fun h ↦ ⟨h.1.1,h.2,h.1.2⟩,fun h ↦ ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩
  simp only [h, translated, partialWeight, atRow, sum_insert hr]

private theorem exchange (r i : Fin N) (hr : r ∉ S) (hi : i ∈ S) (m : ℕ)
    (σ : Perm N) :
    atRow S r i m (σ * Equiv.swap r i) = - atRow S r i m σ := by
  have hri : r ≠ i := fun h ↦ hr (h.symm ▸ hi)
  have hrest : (∑ k ∈ S.erase i, weight k ((σ * Equiv.swap r i) k)) =
      ∑ k ∈ S.erase i, weight k (σ k) := by
    refine sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hki,hk⟩ := mem_erase.mp hk
    have hkr : k ≠ r := fun h ↦ hr (h ▸ hk)
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hkr hki]
  have hsum : weight i ((σ * Equiv.swap r i) r) + partialWeight S (σ * Equiv.swap r i) =
      weight i (σ r) + partialWeight S σ := by
    unfold partialWeight
    rw [← add_sum_erase _ _ hi, ← add_sum_erase S (fun k ↦ weight k (σ k)) hi,
      hrest, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.Perm.mul_apply, Equiv.swap_apply_right, add_left_comm]
  simp only [atRow, hsum]
  simp [signed, Equiv.Perm.sign_swap hri]
  ring


private theorem nonpivot (r i : Fin N) (hr : r ∉ S) (hi : i ∈ S) (m : ℕ) :
    (∑ σ ∈ doubled E π S r i, atRow S r i m σ) = 0 := by
  have hri : r ≠ i := fun h ↦ hr (h.symm ▸ hi)
  refine sum_involution (fun σ _ ↦ σ * Equiv.swap r i) ?_ ?_ ?_ ?_
  · intro σ _
    rw [exchange S r i hr hi m, add_neg_cancel]
  · intro σ _ _ h
    have hh := DFunLike.congr_fun h r
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at hh
    exact hri (σ.injective hh.symm)
  · intro σ hσ
    simp only [doubled, opened, mem_filter, mem_univ, true_and] at hσ ⊢
    obtain ⟨⟨a,b⟩,c⟩ := hσ
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro k hk
      have hkr : k ≠ r := fun e ↦ hk (e.symm ▸ mem_insert_self _ _)
      have hki : k ≠ i := fun e ↦ hk (e.symm ▸ mem_insert_of_mem hi)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hkr hki, a k hk]
    · intro k hk
      rw [Equiv.Perm.mul_apply]
      by_cases he : k = i
      · rw [he, Equiv.swap_apply_right]
        exact c
      · have hkr : k ≠ r := fun e ↦ hr (e ▸ hk)
        rw [Equiv.swap_apply_of_ne_of_ne hkr he]
        exact b k hk
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact b i hi
  · intro σ _
    simp [mul_assoc]

private theorem step (r : Fin N) (hr : r ∉ S) {B cost : ℕ}
    (hrg : Regular E π (insert r S) cost)
    (ih : ∃ k ≤ B, moment S (closed E π S) k ≠ 0) :
    ∃ k ≤ B + cost,
      moment (insert r S) (closed E π (insert r S)) k ≠ 0 := by
  classical
  have hm : ∃ d, ∃ j, moment S (minor E π S r j) d ≠ 0 := by
    obtain ⟨k,_,hk⟩ := ih
    exact ⟨k,π r, by rw [diag E π S r hr]; exact hk⟩
  let d := Nat.find hm
  have hd : d ≤ B := by
    obtain ⟨k,hk,hh⟩ := ih
    refine le_trans (Nat.find_min' hm (m := k) ?_) hk
    exact ⟨π r, by rw [diag E π S r hr]; exact hh⟩
  obtain ⟨j,hj⟩ := Nat.find_spec hm
  let m := d + cost
  have hmc : m ≤ B + cost := Nat.add_le_add_right hd _
  by_contra! hzero
  let P := fun q ↦ translated S (minor E π S r q) m
  have hsup : ∀ q, q ∉ (insert r S).image π → P q = 0 := by
    intro q hq
    simp [P, translated, support E π S r q hq]
  have hdeg : ∀ q, (P q).natDegree ≤ cost := by
    intro q
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    dsimp [P]
    rw [coeff_translated]
    by_cases hkm : k ≤ m
    · have hlt : m - k < d := by unfold m at hkm ⊢; omega
      have hv : moment S (minor E π S r q) (m-k) = 0 :=
        Classical.byContradiction fun hn ↦ Nat.find_min hm hlt ⟨q,hn⟩
      rw [hv, zero_mul]
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp hkm), Nat.cast_zero, mul_zero]
  have hrow : ∀ i ∈ insert r S, (∑ q : Fin N with E i q,
      (P q).comp (X + C (weight i q))) = 0 := by
    intro i hi
    dsimp [P]
    rw [expand E π S r i m]
    rcases mem_insert.mp hi with e|hi
    · subst i
      rw [pivot E π S r hr m]
      exact translated_zero _ _ m fun k hk ↦ hzero k (hk.trans hmc)
    · exact nonpivot E π S r i hr hi m
  have hz := hrg P hsup hdeg hrow j
  dsimp [P] at hz
  rw [coeff_translated, show m - cost = d by simp [m]] at hz
  have hc : (m.choose cost : Poly) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by dsimp [m]; omega)).ne'
  exact mul_ne_zero hj hc hz


private theorem initial :
    ∃ k ≤ 0,
      moment ∅ (closed E π ∅) k ≠ 0 := by
  have he : closed E π ∅ = {π} := by
    ext σ
    simp [closed, DFunLike.ext_iff]
  have hu : (Equiv.Perm.sign π : ℤ) ≠ 0 := (Equiv.Perm.sign π).ne_zero
  refine ⟨0,Nat.zero_le _,?_⟩
  simp [he, moment, signed, hu]

/-- A moment bound on the rows in S and the columns matched to S. -/
def Bound (B : ℕ) : Prop :=
  ∃ d ≤ B, moment S (closed E π S) d ≠ 0

theorem start : Bound E π ∅ 0 := initial E π

theorem insert_row {B cost : ℕ} (r : Fin N) (hr : r ∉ S)
    (hrg : Regular E π (insert r S) cost)
    (ih : Bound E π S B) : Bound E π (insert r S) (B + cost) :=
  step E π S r hr hrg ih

/-- An inserted row with just its matched edge costs nothing. -/
theorem insert_forced {B : ℕ} (r : Fin N) (hr : r ∉ S) (he : E r (π r))
    (unique : ∀ i ∈ S, ¬ E r (π i)) (ih : Bound E π S B) :
    Bound E π (insert r S) B := by
  obtain ⟨m,hm,hh⟩ := ih
  have h : translated (insert r S) (closed E π (insert r S)) m =
      (translated S (closed E π S) m).comp (X + C (weight r (π r))) := by
    rw [← pivot E π S r hr m, ← expand E π S r r m]
    rw [sum_eq_single_of_mem (π r) (mem_filter.mpr ⟨mem_univ _, he⟩)]
    · rw [diag E π S r hr]
    intro j hj hn
    have hout : j ∉ (insert r S).image π := by
      intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      rcases mem_insert.mp hi with rfl|hi
      · exact hn rfl
      · exact unique i hi (mem_filter.mp hj).2
    simp [translated, support E π S r j hout]
  unfold Bound
  by_contra! hz
  have hzero := translated_zero (insert r S) (closed E π (insert r S)) m
    (fun i hi ↦ hz i (hi.trans hm))
  rw [h, comp_X_add_C_eq_zero_iff] at hzero
  have h0 := congrArg (fun p : Polynomial Poly ↦ p.coeff 0) hzero
  simp [coeff_translated,hh] at h0

theorem finish {B : ℕ} (h : Bound E π univ B) : rank E ≤ (B : ℕ∞) := by
  obtain ⟨m,hm,hne⟩ := h
  refine rank_le_of_ne E hm ?_
  have he : closed E π univ = matchings E := by
    ext σ
    simp [closed, matchings, IsPerfectMatching]
  rw [he] at hne
  simpa only [moment, signed, partialWeight, weight, g, f, zsmul_eq_mul] using hne

/-- A row can be added at a cost of at most the number of preceding
rows if the enlarged system has no solution of full degree.
It is enough to test one chain from the empty set to all rows. -/
theorem rank_of_chain
    (hchain : ∃ seq : ℕ → Finset (Fin N),
      seq 0 = ∅ ∧ seq N = univ ∧ ∀ k < N, ∃ r ∉ seq k,
        seq (k+1) = insert r (seq k) ∧ Regular E π (seq (k+1)) (seq k).card) :
    rank E ≤ (N.choose 2 : ℕ∞) := by
  obtain ⟨seq,h0,hN,hc⟩ := hchain
  have bound : ∀ k ≤ N, Bound E π (seq k) ((seq k).card.choose 2) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [h0]
      exact initial E π
    | succ k ih =>
      intro hk
      obtain ⟨r,hr,he,hreg⟩ := hc k hk
      rw [he] at hreg ⊢
      rw [card_insert_of_notMem hr, Nat.choose_succ_succ, Nat.choose_one_right,
        Nat.add_comm (seq k).card]
      exact step E π (seq k) r hr hreg (ih (Nat.le_of_succ_le hk))
  have h := bound N le_rfl
  rw [hN,card_univ,Fintype.card_fin] at h
  exact finish E π h

/-- A single counterexample to the rank inequality would produce a
nonempty subsystem and a nonzero leading coefficient in its polynomial
translation equations. -/
theorem rank_of_regular (h : ∀ U : Finset (Fin N), U.Nonempty → Regular E π U (U.card - 1)) :
    rank E ≤ (N.choose 2 : ℕ∞) := by
  let seq := fun k : ℕ ↦ univ.filter fun i : Fin N ↦ i.val < k
  have h0 : seq 0 = ∅ := by ext; simp [seq]
  have hN : seq N = univ := by ext i; simp [seq]
  refine rank_of_chain E π ⟨seq,h0,hN,?_⟩
  intro k hk
  let r : Fin N := ⟨k,hk⟩
  have hr : r ∉ seq k := by simp [seq,r]
  have he : seq (k+1) = insert r (seq k) := by
    ext i
    simp only [seq, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    dsimp [r]
    omega
  refine ⟨r,hr,he,?_⟩
  have hh := h (seq (k+1)) ⟨r,by simp [seq,r]⟩
  rw [he, card_insert_of_notMem hr, Nat.add_sub_cancel] at hh
  rw [he]
  exact hh

end BipartiteRank.Shift
