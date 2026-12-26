module

public import Holsm.ClusterDipole
public import Holsm.Meter
public import Holsm.PeierlsKernel

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {x y : p.G} {z t w : Site} {R : ℝ}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (r : Representation σ F)

lemma centers_eq (h : 0 ≤ R) : centers R = squareZ R :=
  Finset.insert_eq_of_mem (mem_square.mpr (by simpa))

lemma centers_norm (h : 0 ≤ R) (x : ↥(centers R)) : ‖xy x‖ ≤ R :=
  mem_square.mp (by rw [← centers_eq h]; exact x.property)

namespace Model

variable (A : Model σ ι)

lemma short_window {A : Model σ ι} (a : Bounds A J) (h : 0 ≤ R)
    (u : ↥(A.window R)) : ‖xy u‖ ≤ R+J := by
  obtain ⟨⟨i,s⟩,hb,he⟩ := Finset.mem_image.mp u.property
  obtain ⟨hi,hs⟩ := Finset.mem_product.mp hb
  rw [← he,xy_add]
  exact (norm_add_le ..).trans (add_le_add (centers_norm h ⟨_,hi⟩) (a.support ⟨_,hs⟩))
end Model

namespace Representation

def read (r : Representation σ F) (A : Model σ ι) (R : ℝ) (m : Finset Site) (s : ℝ) (v : Plane) :=
  energy (r.π (inc (A.window R)) (A.test R m s v)) r.v

def uniform (r : Representation σ F) (A : Model σ ι) (R s : ℝ) (v : Plane) :=
  r.read A R (A.window R) s v

/-- The thermodynamic uniform response is measured at the origin. The
positive imaginary frequency is held fixed until R goes to infinity. -/
def metallic (r : Representation σ F) (A : Model σ ι) :=
  ∃ L : ℝ → Plane → ℝ, BM4 L ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ v : Plane, v = axis ∨ v = north →
      Tendsto (fun R => r.uniform A R s v) atTop (𝓝 (L s v))

lemma read_zero (A : Model σ ι) (R s : ℝ) (v : Plane) :
    r.read A R ∅ s v = 0 := by
  simp [read,Model.test,meter,Model.patchContact,Model.patchCurrent,contactAt,flow,field,
    Ward.diamag,bracket,mult,energy]

/-- Uniform in the volume. At fixed R only finitely many masks exist. -/
lemma read_bound (A : Model σ ι) (R s : ℝ) (v : Plane) : ∃ C ≥ (0:ℝ),
    ∀ m ⊆ A.window R, |r.read A R m s v| ≤ C := by
  let f := fun m : ↥(A.window R).powerset => r.read A R m s v
  refine ⟨‖f‖,norm_nonneg _,fun m hm => ?_⟩
  exact norm_le_pi_norm f ⟨m,Finset.mem_powerset.mpr hm⟩

end Representation

end Spin

end Holsm
