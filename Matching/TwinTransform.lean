module

public import Matching.TwinSplit
import Mathlib.Tactic

/-!
# A determinant-preserving change of two columns at each frequency
-/

@[expose] public section
noncomputable section
open Finset
namespace BipartiteRank.Twin

open Matrix Fourier Polynomial
open scoped Matrix
variable {p : ℕ}

def scale (i : Fin p) := (i.val:ℝ) / p
def s (i : Fin p) : ℂ := scale i
def t (i : Fin p) : ℂ := 1 - s i

theorem scale_mem (i : Fin p) : scale i ∈ Set.Icc (0:ℝ) 1 := by
  have hp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by have := i.isLt; omega)
  unfold scale
  exact ⟨by positivity,(div_le_one hp).mpr (by exact_mod_cast i.isLt.le)⟩

theorem mul_s (i : Fin p) : (p:ℂ) * s i = i.val := by
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := i.isLt;omega)
  simp only [s,scale,Complex.ofReal_div,Complex.ofReal_natCast]
  exact mul_div_cancel₀ _ hp

variable (B C : Sq p ℂ)

def scaled : Dbl p ℂ :=
  fromBlocks B C (B * diagonal (fun i => -t i)) (C * diagonal s)

def change₁ (p : ℕ) : Dbl p ℂ :=
  fromBlocks (1 : Sq p ℂ) (-1 : Sq p ℂ) (0 : Sq p ℂ) (1 : Sq p ℂ)

def change₂ (p : ℕ) : Dbl p ℂ :=
  fromBlocks (1 : Sq p ℂ) (0 : Sq p ℂ) (diagonal t : Sq p ℂ) (1 : Sq p ℂ)

def mixed : Dbl p ℂ := scaled B C * change₁ p * change₂ p

theorem mixed_det : (mixed B C).det = (scaled B C).det := by
  rw [mixed,det_mul,det_mul,change₁,change₂,det_fromBlocks_zero₂₁,det_fromBlocks_zero₁₂]
  simp

theorem mixed_apply (j i : Fin p) :
    mixed B C (.inl j) (.inl i) = B j i * s i + C j i * t i ∧
    mixed B C (.inl j) (.inr i) = C j i - B j i ∧
    mixed B C (.inr j) (.inl i) = (C j i - B j i) * s i * t i ∧
    mixed B C (.inr j) (.inr i) = B j i * t i + C j i * s i := by
  simp only [mixed,scaled,change₁,change₂,fromBlocks_multiply,Matrix.mul_one,
    Matrix.mul_neg,Matrix.mul_zero,add_zero,zero_add,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
    fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.add_apply,Matrix.neg_apply,mul_diagonal,t]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

def stretch (p : ℕ) : Dbl p ℂ :=
  fromBlocks (1 : Sq p ℂ) (0 : Sq p ℂ) ((p:ℂ) • (1 : Sq p ℂ)) ((p:ℂ) • (1 : Sq p ℂ))

theorem stretch_det (p : ℕ) : (stretch p).det = (p:ℂ)^p := by
  rw [stretch,det_fromBlocks_zero₁₂,det_smul,det_one,Fintype.card_fin,one_mul,mul_one]

theorem stretch_scaled :
    stretch p * scaled B C =
      fromBlocks B C (.of fun j i => B j i * (i.val:ℂ))
        (.of fun j i => C j i * ((p:ℂ)+i.val)) := by
  rw [scaled,stretch,fromBlocks_multiply]
  simp only [Matrix.smul_mul,Matrix.one_mul,Matrix.zero_mul,add_zero]
  congr 1
  · ext j i
    simp only [of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_diagonal,t]
    linear_combination B j i * mul_s i
  · ext j i
    simp only [of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_diagonal]
    linear_combination C j i * mul_s i

variable (E : Fin (p+p) → Fin (p+p) → Prop) [DecidableRel E]

def test (z : ℂ) := mixed (masked (first E) z) (masked (second E) z)

theorem top_left (z : ℂ) : top E (Fin.castAdd p) z = masked (first E) z := by
  ext j i
  rfl

theorem top_right {z : ℂ} (hz : z^p = 1) :
    top E (Fin.natAdd p) z = masked (second E) z := by
  ext j i
  simp only [top,second,masked,frame,of_apply,Fin.val_natAdd,Nat.add_mul,pow_add,
    pow_mul,hz,one_pow,one_mul]

theorem reduce_eq {z : ℂ} (hz : z^p = 1) :
    reduced E z = stretch p * scaled (masked (first E) z) (masked (second E) z) := by
  rw [stretch_scaled,reduced,top_left,top_right E hz]
  congr 1
  · ext j i
    simp [half,top_left,quot,hz]
  · ext j i
    simp [half,top_right E hz,quot,hz,add_comm]

theorem reduced_value {z : ℂ} (hz : z^p = 1) :
    ((reduced E (Polynomial.X:ℤ[X])).det).eval₂ (Int.castRingHom ℂ) z =
      (p:ℂ)^p * (test E z).det := by
  let f := Polynomial.eval₂RingHom (Int.castRingHom ℂ) z
  change f (reduced E (Polynomial.X:ℤ[X])).det = _
  have e : f Polynomial.X = z := by simp [f]
  rw [map_reduced,e,reduce_eq E hz,det_mul,stretch_det,test,mixed_det]

end BipartiteRank.Twin
