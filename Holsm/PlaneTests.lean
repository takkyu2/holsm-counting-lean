module

public import Holsm.Observable

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace RegionBlock

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {ι : Type} [Fintype ι]
variable {p : RegionBlock F ι} {v : F} {J : ℝ}

def Admissible.observable (m : Admissible p v J) (ρ : ι → Plane) (n : ℕ)
    (R r : ℝ) (q : Plane) (i j : p.G) : ℂ :=
  if sep p.d i j ≤ R then
    ⟪v,p.π (localCorr (m.localHerm j R) (approxKernel n) r (p.bare ρ q) i j) v⟫_ℂ
  else 0

lemma Admissible.observation_eq (m : Admissible p v J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (ρ : ι → Plane) (n : ℕ) (R r : ℝ) (q : Plane) :
    (m.observation.dynamics ha q ρ).finiteCoeff (approxKernel n) r R = m.observable ρ n R r q := by
  let L := m.observation.dynamics ha q ρ
  funext i j
  unfold LocalDynamics.finiteCoeff Admissible.observable
  split
  ·   rw [← m.matrix,phi_local _ _ (approx_time n),
        m.bare_image]
      have he := m.patch_image j R
      have eq : ∀ X : Op m.src.E, ∀ hx : IsSelfAdjoint X, X = fragmentH m.src j R →
          localCorr hx (approxKernel n) r (cell m.src q ρ (p.charges v)) i j =
          localCorr (L.fragment j R) (approxKernel n) r (cell m.src q ρ (p.charges v)) i j := by
        rintro _ _ rfl
        rfl
      rw [eq _ _ he]
  · rfl

end RegionBlock

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {ι : Type} [Fintype ι]
variable {v : F} {J : ℝ} {p : ℕ → RegionBlock F ι} {ρ : ι → Plane}

def planeTests (m : ∀ i, (p i).Admissible v J) (ρ : ι → Plane) : LocalTests :=
  fun n R r q i => actual (p i).d ((m i).observable ρ n R r q) q

lemma plane_eq (m : ∀ i, (p i).Admissible v J)
    (ha : (Fintype.card ι:ℝ) ≤ J) (ρ : ι → Plane) :
    planeTests m ρ = readingsAt (fun i => (m i).observation) ha ρ := by
  funext n R r q i
  rw [planeTests,readingsAt,LocalDynamics.localValue,(m i).observation_eq ha]

lemma plane_bottom (m : ∀ i, (p i).Admissible v J) :
    nearGround (fun i => (m i).src) := by
  have hh (i : ℕ) : (m i).src.K (m i).src.Ω = 0 := (m i).ground.bottom
  unfold nearGround
  simp only [hh,norm_zero]
  exact tendsto_const_nhds

lemma plane_bm (m : ∀ i, (p i).Admissible v J)
    (ha : (Fintype.card ι:ℝ) ≤ J)
    (l : Tendsto (fun i => side (p i).G) atTop atTop)
    (g : Tendsto (fun i => breadth (p i).d) atTop atTop) (hb : localBM (planeTests m ρ)) :
    BM34 (fun i => (m i).src) (measured (fun i => (m i).observation) ρ) := by
  rw [plane_eq m ha] at hb
  exact (compatible_readings (fun i => (m i).observation) ha ρ l g (plane_bottom m)).bm.mp hb

end Holsm
