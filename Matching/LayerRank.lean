module

public import Matching.Staircase

/-!
# A determinant certificate for the exact first nonzero moment

For a coloring of the rows with a common neighborhood in each color
class, assign a row its number of later rows of the same color. A
determinant involving just the second variable tests whether the first
possible degree really occurs. No independence of the row variables is
assumed.
-/

@[expose] public section
noncomputable section
open Finset
namespace BipartiteRank.Layers

variable {N : ℕ} (E : Fin N → Fin N → Prop) [DecidableRel E]
variable {R : Type*} [CommRing R]

def matrix (y : R) (k : Fin N → ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ if E i j then y ^ (j.val * k i) else 0

def signed (x y : R) (d : ℕ) :=
  ∑ σ ∈ matchings E, ((Equiv.Perm.sign σ : ℤ) : R) *
    (∑ i, x^i.val * y^(σ i).val)^d

theorem det_expansion (y : R) (k : Fin N → ℕ) :
    (matrix E y k).det = ∑ σ ∈ matchings E,
      ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, y^((σ i).val * k i) := by
  rw [← Matrix.det_transpose,Matrix.det_apply',matchings,sum_filter]
  refine sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.transpose_apply,matrix,Matrix.of_apply]
  by_cases h : IsPerfectMatching E σ
  · simp only [ite_eq_left h,ite_eq_left (h _)]
  · rw [ite_eq_right h]
    unfold IsPerfectMatching at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (by simp [hi]),mul_zero]

theorem expansion (x y : R) (d : ℕ) :
    signed E x y d = ∑ k ∈ piAntidiag (univ : Finset (Fin N)) d,
      (Nat.multinomial univ k : R) * (matrix E y k).det * x ^ weight k := by
  unfold signed
  simp_rw [sum_pow_eq_sum_piAntidiag,Finset.mul_sum,mul_pow,prod_mul_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [det_expansion,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun σ _ ↦ ?_
  simp only [weight,← pow_mul,← prod_pow_eq_pow_sum]
  ac_rfl

open MvPolynomial in
theorem g_signed (d : ℕ) : g E d = signed E (X 0 : Poly) (X 1) d := by
  simp only [signed,g,f,zsmul_eq_mul]

variable {C : Type} [DecidableEq C] (c : Fin N → C)

def Groups : Prop := ∀ i j, c i = c j → ∀ a, E i a ↔ E j a

omit [DecidableEq C] in
theorem separates (hc : Groups E c) {y : R} {k : Fin N → ℕ}
    (h : (matrix E y k).det ≠ 0) : Separate c k := by
  intro i j he hk
  by_contra hne
  apply h
  refine Matrix.det_zero_of_row_eq hne (funext fun a ↦ ?_)
  simp only [matrix,Matrix.of_apply,hk,hc i j he]

theorem lower (hc : Groups E c) {d : ℕ} (hd : d < level c) : g E d = 0 := by
  rw [g_signed,expansion]
  refine sum_eq_zero fun k hk ↦ ?_
  have he := (mem_piAntidiag.mp hk).1
  have hz : (matrix E (MvPolynomial.X 1 : Poly) k).det = 0 := by
    by_contra hn
    exact hd.not_ge ((level_min c (separates E c hc hn)).trans_eq he)
  rw [hz,mul_zero,zero_mul]

open Polynomial

def certificate := (matrix E (X : Polynomial ℤ) (height c)).det

theorem mapped_det (y : R) (k : Fin N → ℕ) :
    (matrix E (Polynomial.C y) k).det = Polynomial.C (matrix E y k).det := by
  rw [det_expansion,det_expansion,map_sum]
  simp only [map_mul,map_prod,map_intCast,map_pow]

theorem coeff_leading (hc : Groups E c) :
    (signed E (X : Polynomial (Polynomial ℤ)) (Polynomial.C X) (level c)).coeff
       (weight (height c)) =
    (Nat.multinomial univ (height c) : Polynomial ℤ) * certificate E c := by
  rw [expansion,finsetSum_coeff]
  have term (k : Fin N → ℕ) :
      ((Nat.multinomial univ k : Polynomial (Polynomial ℤ)) *
        (matrix E (Polynomial.C (X : Polynomial ℤ)) k).det * X^weight k).coeff (weight (height c)) =
      if weight (height c) = weight k then
        (Nat.multinomial univ k : Polynomial ℤ) * (matrix E (X : Polynomial ℤ) k).det else 0 := by
    rw [mapped_det,← map_natCast (Polynomial.C : Polynomial ℤ →+* Polynomial (Polynomial ℤ)),
      ← map_mul,coeff_C_mul_X_pow]
  simp_rw [term]
  have hmem : height c ∈ piAntidiag univ (level c) :=
    mem_piAntidiag.mpr ⟨rfl,fun i _ ↦ mem_univ _⟩
  rw [sum_eq_single_of_mem (height c) hmem]
  · rw [ite_eq_left rfl]; rfl
  · intro k hk hne
    split
    next hw =>
      by_cases h : (matrix E (X : Polynomial ℤ) k).det = 0
      · rw [h,mul_zero]
      exact (hne (unique c (separates E c hc h) (mem_piAntidiag.mp hk).1 hw)).elim
    next => rfl

theorem rank_of_certificate (hc : Groups E c) (h : certificate E c ≠ 0) :
    rank E = (level c : ℕ∞) := by
  apply rank_eq_of_first E _ (fun _ hd ↦ lower E c hc hd)
  intro hz
  let u : Fin 2 → Polynomial (Polynomial ℤ) := fun i ↦
    if i = 0 then X else Polynomial.C X
  have h0 := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom _) u) hz
  have hv : signed E (X : Polynomial (Polynomial ℤ)) (Polynomial.C X) (level c) = 0 := by
    rw [g_signed] at h0
    simpa only [signed,map_sum,map_mul,map_intCast,map_pow,MvPolynomial.eval₂Hom_X',
      show u 0 = X by rfl,show u 1 = Polynomial.C X by rfl,map_zero] using h0
  have hcoeff := coeff_leading E c hc
  rw [hv,coeff_zero] at hcoeff
  have hpos : (Nat.multinomial univ (height c) : Polynomial ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'
  exact mul_ne_zero hpos h hcoeff.symm

end BipartiteRank.Layers
