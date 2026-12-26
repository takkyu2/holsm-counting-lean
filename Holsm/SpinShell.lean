module

public import Holsm.SpinProbe

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {r : Representation σ F} {b : ℕ → Reference A}

/-- Open-shell multiplicity on microscopic tori. The state used to measure the
optical response is the limit on every fixed local observable. No
speed of convergence, isolation or ground-space dimension enters. -/
theorem shell (g : growing (fun i => (b i).p.q))
    {ε : ℕ → ℝ} (hu : Tendsto ε atTop (𝓝 0))
    (he : ∀ i, (b i).Ω ∈ levels (b i).K (Icc 0 (ε i)))
    (ll : localLimit b r) (hb : r.metallic A) :
    ∃ c > 0, ∀ E > 0, ∀ δ ∈ Ioo (0:ℝ) (1/2), ∀ d > (0:ℝ),
    ∀ᶠ i in atTop, ∀ k : AddChar (b i).p.G ℂ, ∀ u : Plane, ‖u‖ ≤ c*E →
      (∀ z : Site, (k - (b i).k) ((b i).p.q z) = phase (pairing u (xy z)) 1) →
      vol (b i).p.G ^ d ≤
        (countAt (b i).K ((b i).X.T (b i).N) k (Ioo ((1-δ)*E) ((1+δ)*E)) : ℝ) := by
  obtain ⟨J,_,a⟩ := bounds_exist A 0
  obtain ⟨n,hn⟩ := eventually_atTop.mp (g (8*J))
  let t := fun i => b (i+n)
  have m (i) : Room A (t i).p J := ⟨a,hn _ (Nat.le_add_left n i)⟩
  have h := tendsto_add_atTop_nat n
  have gt : growing (fun i => (t i).p.q) := fun R => h.eventually (g R)
  have lt' : localLimit t r := fun S Y η hη => h.eventually (ll S Y η hη)
  obtain ⟨c,hc,hc'⟩ := torus_shell (B:=fun i => (t i).crystal) (fun i => (t i).model (m i))
    gt (hu.comp h) (fun i => he (i+n)) (lt'.optical m gt hb)
  refine ⟨c,hc,fun E hE δ hδ d hd => ?_⟩
  obtain ⟨j,hj⟩ := eventually_atTop.mp (hc' E hE δ hδ d hd)
  filter_upwards [eventually_ge_atTop (j+n)] with i hi
  obtain ⟨l,rfl⟩ : ∃ l, i = l+n := ⟨i-n,by omega⟩
  intro k u hu₀ hu₁
  refine hj l (by omega) k (mesh_iff.mpr ⟨u,?_,by rwa [sub_zero]⟩)
  intro x
  have hm := hu₁ ((b (l+n)).p.line x)
  rw [(b (l+n)).p.shortest.section'] at hm
  exact hm

end Spin

end Holsm
