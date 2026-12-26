module

public import Holsm.UniformValue

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Ward

variable {ι : Type} [Fintype ι] {ρ : ι → Plane}
variable {s : Source} {J M r t δ : ℝ} {B : ι → s.G → Op s.E}
variable {p : AddChar s.G ℂ} {v q : Plane} {i j : s.G} {c b : Coeff s.G ι}

variable {T C R u ε : ℝ} {n : ℕ}

lemma one_bin (m : Observation s B J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (hρ : ∀ a, ‖ρ a‖ ≤ J) (hv : ‖v‖ = 1)
    (ht : t ∈ Ioc (0:ℝ) 1) (ht' : 4*t*J ≤ 1)
    (hδ : δ ≤ t^2) (ht₀ : 2*t ≤ 1) (hR : R ∈ Icc 0 (s.width (pad J)))
    (hT : 0 < T) (hC : 0 < C) (hr : r ∈ Ioc (0:ℝ) 1)
    (hf : timeBound (fun z => (approxKernel n z:ℂ)) T C 0)
    (hu : 0 < u) (hn : (15/16:ℝ)^n ≤ u) (hε : precision (stressBound J) (r^2)*u ≤ r^2*ε)
    (h₁ : 4*stressBound J*relative s J t ≤ t^2*u)
    (h₂ : variation J T C r*relative s J t + t^2 * binCost J T C r R t ≤ t^2*u)
    (h₃ : vol s.G * wardError (J^2) ‖s.K s.Ω‖ ≤ (mesh s.d (t • v) δ).card * t^2 * u)
    (h₄ : vol s.G * readingError (pad J) T C r (energy s.K s.Ω) ≤
        (mesh s.d (t • v) δ).card * t^2 * u)
    {F : ℝ} (h₅ : |uniformValue m ha ρ n R r v - F| ≤ u) :
    let S := mesh s.d (t • v) δ
    |(∑ p ∈ S, response m.pos.1 r (physicalMode (t • v) p ρ (mask s B)) s.Ω) - S.card*(F*t^2)| ≤
      S.card*(ε*t^2) := by
  intro S
  let q := t • v
  let D := cell s q ρ B
  let Y (p : AddChar s.G ℂ) := bracket s.K (four p D)
  let C₀ := contact s J B (dipole s.d ρ v)
  let L := localCurrent m ha ρ v n r R
  let w (A : Op s.E) := response m.pos.1 r A s.Ω
  let sample₀ (p) := sample m.pos.1 (approxKernel n) r (Y p) s.Ω
  let y (p) := energy (signed m.pos.1 (approxKernel n) r (Y p)) s.Ω
  let x := (S.card:ℝ)*t^2
  have h₀ : C₀ ≤ stressBound J :=
    (le_abs_self _).trans (contact_bound m ha (dipole_small m.atoms.grid hρ hv))
  have hb : |(∑ p ∈ S, energy (diamag s.K (four p D)) s.Ω) - x*C₀| ≤ x*u := by
    unfold x
    rw [mul_assoc,mul_assoc]
    exact flat fun p hp => (contact_change m ha hρ hv ht ht' hp hδ).trans h₁
  have hy : |∑ p ∈ S, y p - x*L| ≤ x*u := by
    unfold x
    rw [mul_assoc,mul_assoc]
    exact flat fun p hp => (discrepancy_bound m ha hρ hv ht ht' hδ ht₀ hR hT hC hr hf hp).trans h₂
  have hz : (1-(15/16:ℝ)^n)*(∑ p ∈ S, w (Y p)) ≤ ∑ p ∈ S, sample₀ p ∧
      ∑ p ∈ S, sample₀ p ≤ ∑ p ∈ S, w (Y p) := by
    rw [Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun p _ => (approx_response m.pos hr.1 n _ _).1,
      Finset.sum_le_sum fun p _ => (approx_response m.pos hr.1 n _ _).2⟩
  have hw := (mean m.pos hr (m.dynamics ha q ρ).norm (sq_nonneg _) m.unit S).trans h₃
  have hm := (velocity_discrepancy m ha ρ q hT hC hr.1 hf S).trans h₄
  have h₆ : |C₀-L/r^2-F| ≤ u := h₅
  simp only [← cell_four]
  rw [mul_comm F (t^2),mul_comm ε (t^2),← mul_assoc,← mul_assoc]
  exact assemble (by positivity) (Finset.sum_nonneg fun _ _ => response_nn m.pos _ _ _)
    (pow_pos hr.1 2) h₀ (stress_pos m.atoms.grid.jpos).le hu (by positivity) hn
    (pow_le_one₀ (by norm_num) (by norm_num)) hε hw hb hz hm hy h₆

end Ward

end Holsm
