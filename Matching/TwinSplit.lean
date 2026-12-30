module

public import Matching.PeriodBounds
import Mathlib.Tactic

/-!
# Factoring the determinant when one side repeats
-/

@[expose] public section
noncomputable section
open Finset
namespace BipartiteRank.Twin

open Matrix Fourier Polynomial
open scoped Matrix
variable {p : ℕ}

abbrev Sides (p : ℕ) := Fin p ⊕ Fin p
abbrev Sq (p : ℕ) (R : Type*) := Matrix (Fin p) (Fin p) R
abbrev Dbl (p : ℕ) (R : Type*) := Matrix (Sides p) (Sides p) R

variable {R : Type*} [CommRing R]
variable (E : Fin (p+p) → Fin (p+p) → Prop) [DecidableRel E]

abbrev first (i j : Fin p) := E (Fin.castAdd p i) (Fin.castAdd p j)
abbrev second (i j : Fin p) := E (Fin.natAdd p i) (Fin.castAdd p j)

def twins : Prop :=
  ∀ (i : Fin (p+p)) (j : Fin p), E i (Fin.natAdd p j) ↔ E i (Fin.castAdd p j)

def full (x : R) : Sq (p+p) R :=
  .of fun j i => if E i j then x^(i.val*j.val) else 0

def top (v : Fin p → Fin (p+p)) (x : R) : Sq p R :=
  .of fun j i => if E (v i) (Fin.castAdd p j) then x^((v i).val*j.val) else 0

def quot (p i : ℕ) (x : R) := ∑ r ∈ range i, (x^p)^r

def half (v : Fin p → Fin (p+p)) (x : R) : Sq p R :=
  .of fun j i => top E v x j i * quot p (v i).val x

def reduced (x : R) : Dbl p R :=
  fromBlocks (top E (Fin.castAdd p) x) (top E (Fin.natAdd p) x)
    (half E (Fin.castAdd p) x) (half E (Fin.natAdd p) x)

theorem full_det : (full E (X:ℤ[X])).det = generating E := by
  symm
  rw [Matrix.det_apply',generating,matchings,sum_filter]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases he : IsPerfectMatching E π
  · rw [ite_eq_left he]
    simp only [zsmul_eq_mul,full,of_apply,ite_eq_left (he _),weight,Finset.prod_pow_eq_pow_sum]
  · rw [ite_eq_right he]
    unfold IsPerfectMatching at he
    push Not at he
    obtain ⟨i,hi⟩ := he
    rw [prod_eq_zero (i:=i) (mem_univ _) (by simp [full,hi]),mul_zero]

theorem join_row (h : twins E) (v : Fin p → Fin (p+p)) (x : R) (i j : Fin p) :
    full E x (Fin.natAdd p j) (v i) =
      top E v x j i + (x^p-1) * half E v x j i := by
  simp only [half,top,full,of_apply,h (v i) j,Fin.val_natAdd]
  by_cases e : E (v i) (Fin.castAdd p j)
  · rw [ite_eq_left e,ite_eq_left e,mul_left_comm (x^p-1),quot,mul_geom_sum,
      Nat.mul_add,pow_add,←pow_mul,Nat.mul_comm p (v i).val]
    ring
  · simp [e]

theorem split (h : twins E) (x : R) :
    (full E x).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (1 : Sq p R) (0 : Sq p R) (1 : Sq p R) ((x^p-1) • (1 : Sq p R)) *
        reduced E x := by
  rw [reduced,fromBlocks_multiply]
  simp only [Matrix.one_mul,Matrix.zero_mul,add_zero,Matrix.smul_mul]
  ext j i
  rcases j with j|j <;> rcases i with i|i <;>
    simp only [submatrix_apply,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
      fromBlocks_apply₁₁,fromBlocks_apply₂₁,fromBlocks_apply₁₂,fromBlocks_apply₂₂,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  · rfl
  · rfl
  · exact join_row E h (Fin.castAdd p) x i j
  · exact join_row E h (Fin.natAdd p) x i j

theorem factor (h : twins E) (x : R) :
    (full E x).det = (x^p-1)^p * (reduced E x).det := by
  rw [←det_submatrix_equiv_self (@finSumFinEquiv p p) (full E x),split E h,det_mul,
    det_fromBlocks_zero₁₂,det_smul,det_one,Fintype.card_fin,one_mul,mul_one]

theorem map_reduced {S : Type*} [CommRing S] (f : R →+* S) (x : R) :
    f (reduced E x).det = (reduced E (f x)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [RingHom.mapMatrix_apply,reduced,top,half,quot,apply_ite f]

theorem remove (hp : 0 < p) (h : twins E)
    (hz : ∀ m ≤ (p+p).choose 2, g E m = 0) :
    (X-1)^(2*p*(p-1)+1) ∣ (reduced E (X:ℤ[X])).det := by
  have budget : (p+p).choose 2 = p + 2*p*(p-1) := by
    have e := Period.twice (p+p)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    simp only [Nat.succ_eq_add_one,show r+1+(r+1)-1 = 2*r+1 by omega,Nat.add_sub_cancel] at e ⊢
    nlinarith
  have prime : Prime (X-1 : ℤ[X]) := by simpa using (prime_X_sub_C (1:ℤ))
  let F : ℤ[X] := ∑ i ∈ range p, X^i
  have ne : ¬ (X-1 : ℤ[X]) ∣ F^p := by
    rw [← C_1,dvd_iff_isRoot,IsRoot.def]
    simp [F,eval_finsetSum,hp.ne']
  have v := vanish E hz
  have u : (X:ℤ[X])^p-1=(X-1)*F := (mul_geom_sum X p).symm
  rw [budget,add_assoc,←full_det,factor E h,u,mul_pow,pow_add,mul_assoc ((X-1 : ℤ[X])^p),
    mul_dvd_mul_iff_left (pow_ne_zero _ prime.ne_zero)] at v
  exact prime.pow_dvd_of_dvd_mul_left _ ne v

end BipartiteRank.Twin
