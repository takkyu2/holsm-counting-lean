module

public import Holsm.CurrentVariation
public import Holsm.Velocity
public import Holsm.WardScalar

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

def localCurrent (m : Observation s B J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (ρ : ι → Plane) (v : Plane) (n : ℕ) (r R : ℝ) :=
  actual s.d (fun i j => if sep s.d i j ≤ R then
    ⟪s.Ω,localCorr ((m.dynamics ha 0 ρ).fragment j R)
      (approxKernel n) r (current s J B (dipole s.d ρ v)) i j s.Ω⟫_ℂ else 0) 0

def uniformValue (m : Observation s B J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (ρ : ι → Plane) (n : ℕ) (R r : ℝ) (v : Plane) :=
  contact s J B (dipole s.d ρ v) - localCurrent m ha ρ v n r R / r^2

def binCost (J T C r R t : ℝ) :=
  2*LocalDynamics.totalScale (pad J) T C r * (2*t) +
    LocalDynamics.totalScale (pad J) T C r * Real.exp (-4*R)

lemma near_zero (hv : ‖v‖ = 1) (ht : t ∈ Ioc (0:ℝ) 1) (hδ : δ ≤ t^2)
    (hp : p ∈ mesh s.d (t • v) δ) : p ∈ mesh s.d 0 (2*t) := by
  obtain ⟨z,hz,hz'⟩ := mesh_iff.mp hp
  have he : ‖t • v‖ = t := by rw [norm_smul,hv,Real.norm_of_nonneg ht.1.le,mul_one]
  apply mesh_iff.mpr
  refine ⟨z,hz,?_⟩
  rw [sub_zero]
  nlinarith [norm_sub_norm_le z (t • v),ht.1,ht.2]

lemma discrepancy_bound (m : Observation s B J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (hρ : ∀ a, ‖ρ a‖ ≤ J) (hv : ‖v‖ = 1)
    (ht : t ∈ Ioc (0:ℝ) 1) (ht' : 4*t*J ≤ 1)
    (hδ : δ ≤ t^2) (ht₀ : 2*t ≤ 1) (hR : R ∈ Icc 0 (s.width (pad J)))
    (hT : 0 < T) (hC : 0 < C) (hr : r ∈ Ioc (0:ℝ) 1)
    (hf : timeBound (fun z => (approxKernel n z:ℂ)) T C 0)
    (hp : p ∈ mesh s.d (t • v) δ) :
    |energy (signed m.pos.1 (approxKernel n) r (bracket s.K (four p (cell s (t • v) ρ B)))) s.Ω -
      t^2*localCurrent m ha ρ v n r R| ≤
        variation J T C r * relative s J t + t^2 * binCost J T C r R t := by
  have hh := change m ha hρ hv ht ht' hp hδ hT hC hr.1 hf
  have hm := dynamics m ha (dipole_small m.atoms.grid hρ hv)
  have hb := hm.bin_error hT hC hr.1 hf hR ht₀ (near_zero hv ht hδ hp)
  refine (abs_sub_le _ _ _).trans (add_le_add hh ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg t)]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg t)

lemma velocity_discrepancy (m : Observation s B J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (ρ : ι → Plane) (q : Plane)
    (hT : 0 < T) (hC : 0 < C) (hr : 0 < r)
    (hf : timeBound (fun z => (approxKernel n z:ℂ)) T C 0) (S : Finset (AddChar s.G ℂ)) :
    let Y (p : AddChar s.G ℂ) := bracket s.K (four p (cell s q ρ B))
    |(∑ p ∈ S, energy (signed m.pos.1 (approxKernel n) r (Y p)) s.Ω) -
      ∑ p ∈ S, sample m.pos.1 (approxKernel n) r (Y p) s.Ω| ≤
      vol s.G * readingError (pad J) T C r (energy s.K s.Ω) := by
  intro Y
  have h := reading_error m.pos m.unit (velocity_bound m ha ρ q) hT hC hr hf
  simp only [four_velocity] at h
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)).trans h)

end Ward

end Holsm
