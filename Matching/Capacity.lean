module

public import Matching.FilledSpan
import Mathlib.Tactic

/-!
# A lower bound on matching rank from ordinary rank

At any one exponent, the rows of a surviving term must come from
linearly independent rows of the adjacency matrix. Fill the cheapest
levels first, up to this capacity.
-/

@[expose] public section
noncomputable section
open Finset Module
namespace BipartiteRank.Capacity
open Layers Filled

variable {N : ℕ} {E : Fin N → Fin N → Prop} [DecidableRel E]
variable {S : Type*} [CommRing S] {y : S} {k : Fin N → ℕ}

def groupAt (k : Fin N → ℕ) (t : ℕ) := univ.filter fun i ↦ k i = t

theorem independent (hd : (matrix E y k).det ≠ 0) (t : ℕ) :
    LinearIndepOn ℚ (adjacency E).row (groupAt k t) := by
  obtain ⟨z,hz⟩ := Filled.specialize hd
  let F : Row N →ₗ[ℚ] Row N :=
    { toFun := fun v j ↦ v j * z ^ (j.val * t)
      map_add' := by intros; ext; simp [add_mul]
      map_smul' := by intros; ext; simp [mul_assoc] }
  refine LinearIndepOn.of_comp F ?_
  refine ((Matrix.linearIndependent_rows_of_det_ne_zero hz).linearIndepOn _).congr ?_
  intro i hi
  have he : k i = t := (mem_filter.mp hi).2
  funext j
  change (matrix E z k) i j = (adjacency E) i j * z ^ (j.val*t)
  by_cases h : E i j <;> simp [matrix,adjacency,he,h]

theorem size (hd : (matrix E y k).det ≠ 0) (t : ℕ) :
    (groupAt k t).card ≤ (adjacency E).rank := by
  have h := Submodule.finrank_mono
    (rows_mono (adjacency E).row (subset_univ (groupAt k t)))
  rwa [dim_eq (independent hd t),dim_all] at h

theorem ceiling (hd : (matrix E y k).det ≠ 0) (q : ℕ) :
    N*q ≤ (∑ i, k i) + (adjacency E).rank * (q+1).choose 2 := by
  have h1 (i : Fin N) : q ≤ k i + ∑ t ∈ range q, if k i = t then q-t else 0 := by
    by_cases h : k i < q
    · rw [sum_ite_eq,ite_eq_left (mem_range.mpr h)]
      omega
    · omega
  have h2 (t : ℕ) : (∑ i, if k i = t then q-t else 0) ≤
      (adjacency E).rank * (q-t) := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (size hd t)
  have h3 : (∑ t ∈ range q, (q-t)) = (q+1).choose 2 := by
    rw [← sum_range_reflect (fun t ↦ q-t)]
    have he : (∑ t ∈ range q, (q-(q-1-t))) = ∑ t ∈ range q, (t+1) := by
      refine sum_congr rfl fun t ht ↦ ?_
      have := mem_range.mp ht
      omega
    have ha := sum_range_succ' (fun t : ℕ ↦ t) q
    simp only [add_zero] at ha
    rw [he,← ha,sum_range_id,Nat.choose_two_right]
  have h := sum_le_sum (s := univ) (fun i _ ↦ h1 i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_add_distrib,
    sum_comm (s := (univ : Finset (Fin N))) (t := range q)] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  refine (sum_le_sum (s := range q) (fun t _ ↦ h2 t)).trans_eq ?_
  rw [← Finset.mul_sum,h3]

theorem lower (E : Fin N → Fin N → Prop) [DecidableRel E] (q : ℕ) :
    ((N*q - (adjacency E).rank * (q+1).choose 2 : ℕ) : ℕ∞) ≤ rank E := by
  refine le_iInf₂ fun m hm ↦ ENat.natCast_le_natCast.mpr ?_
  by_contra! h
  apply hm
  rw [g_signed,expansion]
  refine sum_eq_zero fun k hk ↦ ?_
  have e := (mem_piAntidiag.mp hk).1
  have he : (matrix E (MvPolynomial.X 1 : Poly) k).det = 0 := by
    by_contra hn
    have hq := ceiling hn q
    rw [show (∑ i, k i) = m from e] at hq
    omega
  rw [he,mul_zero,zero_mul]

end BipartiteRank.Capacity
