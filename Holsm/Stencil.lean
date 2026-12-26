module

public import Holsm.Frequency

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {ρ : ι → Plane} {w : ι → κ → ℝ} {J : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {d : G → Plane} {z : κ → G}

def barycentric (ρ : ι → Plane) (a : ι) : Fin 3 → ℝ :=
  ![1 - (ρ a).1 - (ρ a).2, (ρ a).1, (ρ a).2]

lemma stencil_exists (h : Grid d J) (hA : (Fintype.card ι:ℝ) ≤ J) (hr : ∀ a, ‖ρ a‖ ≤ J) :
    ∃ z : Fin 3 → G, Stencil d ρ z (barycentric ρ) (3*J) := by
  obtain ⟨x,hx⟩ := h.east
  obtain ⟨y,hy⟩ := h.north
  have he : d y = north := hy
  have hj := h.one
  have hl : J ≤ 3*J := by linarith
  refine ⟨![0,x,y],by linarith,hA.trans hl,by simp; linarith,fun a => (hr a).trans hl,?_,?_,?_,?_⟩
  · intro k
    fin_cases k <;> simp [hx,he,h.zero] <;> linarith
  · intro a k
    have h₁ : |(ρ a).1| ≤ J := (show |(ρ a).1| ≤ ‖ρ a‖ by simp [Prod.norm_def]).trans (hr _)
    have h₂ : |(ρ a).2| ≤ J := (show |(ρ a).2| ≤ ‖ρ a‖ by simp [Prod.norm_def]).trans (hr _)
    fin_cases k <;> simp [barycentric] <;> try linarith
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  · intro a
    simp [Fin.sum_univ_three,barycentric]
    ring
  · intro a
    ext <;> simp [Fin.sum_univ_three,barycentric,h.zero,hx,he,axis,north]

def orbitPhase (q y : Plane) := phase (-pairing q y) 1

def symbolAt (p : AddChar G ℂ) (z : κ → G) (w : ι → κ → ℝ) (a : ι) :=
  ∑ k, (w a k:ℂ)*p (-(z k))

def phaseRate (J : ℝ) := 4*J^2+J*J*(2*J+4*J^2)

lemma phase_remainder {q y : Plane} (ht : 2*‖q‖*J ≤ 1) (hy : ‖y‖ ≤ J) :
    ‖orbitPhase q y - (1+((-pairing q y:ℝ):ℂ)*Complex.I)‖ ≤ 4*J^2*‖q‖^2 := by
  have hh : ‖((-pairing q y:ℝ):ℂ)*Complex.I‖ ≤ 2*‖q‖*J := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_neg]
    exact (pair_le q y).trans (mul_le_mul_of_nonneg_left hy (by positivity))
  rw [orbitPhase,phase,mul_one,← sub_sub]
  exact (Complex.norm_exp_sub_one_sub_id_le (hh.trans ht)).trans
    ((pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (by ring))

omit [AddCommGroup G] [Fintype G] in
lemma Stencil.linear (b : Stencil d ρ z w J) (q : Plane) (a : ι) :
    ∑ k, (w a k:ℂ)*(1+((-pairing q (d (z k)):ℝ):ℂ)*Complex.I) =
      1+((-pairing q (ρ a):ℝ):ℂ)*Complex.I := by
  have he : ∑ k, w a k * (-pairing q (d (z k))) = -pairing q (ρ a) := by
    rw [← b.first a]
    simp only [pairing,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [mul_add,mul_one,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Complex.ofReal_mul,← Complex.ofReal_sum,b.mass,he,Complex.ofReal_one]

lemma Stencil.estimate (b : Stencil d ρ z w J) {q : Plane} {p : AddChar G ℂ}
    (ht : 2*‖q‖*J ≤ 1) (hp : p ∈ mesh d q (‖q‖^2)) (a : ι) :
    ‖orbitPhase q (ρ a) - symbolAt p z w a‖ ≤ phaseRate J*‖q‖^2 := by
  obtain ⟨u,hu,hu'⟩ := mesh_iff.mp hp
  have hj := zero_lt_one.trans_le b.one
  let L y := 1 + ((-pairing q y:ℝ):ℂ)*Complex.I
  have hc (k) : ‖L (d (z k)) - p (-(z k))‖ ≤ (2*J+4*J^2)*‖q‖^2 := by
    have he : p (-(z k)) = orbitPhase u (d (z k)) := by
      rw [AddChar.map_neg_eq_conj,hu,← phase_neg]
      simp [orbitPhase,phase]
    rw [he,norm_sub_rev]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (orbitPhase q (d (z k))) _).trans ?_
    have hf := phase_lip (-pairing u (d (z k))) (-pairing q (d (z k)))
    rw [neg_sub_neg,← neg_sub (pairing u _) (pairing q _),abs_neg,
      show pairing u (d (z k))-pairing q (d (z k)) = pairing (u-q) (d (z k)) by
        simp only [pairing,Prod.fst_sub,Prod.snd_sub]; ring] at hf
    have hg : |pairing (u-q) (d (z k))| ≤ 2*‖q‖^2*J :=
      (pair_le ..).trans (by gcongr; exact b.short k)
    exact (add_le_add (hf.trans hg) (phase_remainder ht (b.short k))).trans_eq (by ring)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (L (ρ a)) _).trans
    ((add_le_add (phase_remainder ht (b.place a)) (show ‖L (ρ a) - symbolAt p z w a‖ ≤ J*(J*((2*J+4*J^2)*‖q‖^2)) from ?_)).trans_eq ?_)
  · unfold L symbolAt
    rw [← b.linear q a,← Finset.sum_sub_distrib]
    refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ (J*((2*J+4*J^2)*‖q‖^2)) ?_).trans ?_)
    · intro k _
      rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (b.bound a k) (hc k) (norm_nonneg _) hj.le
    · rw [nsmul_eq_mul,Finset.card_univ]
      exact mul_le_mul_of_nonneg_right b.terms (by positivity)
  · unfold phaseRate
    ring

end Holsm
