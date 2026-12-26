module

public import Holsm.SeamLocal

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

structure Controls (A : Model σ ι) (J M : ℝ) : Prop where
  size : Bounds A J
  large : 1000*J ≤ M
  surface : surfaceRate A J ≤ M
  physical : more (3*J) ≤ M
  overlap : J*(1+2*J)^2 ≤ M

lemma Bounds.controls (h : Bounds A J) : ∃ M, Controls A J M := by
  let M := max (1000*J) (max (surfaceRate A J) (max (more (3*J)) (J*(1+2*J)^2)))
  have h₀ := le_max_right (1000*J) (max (surfaceRate A J) (max (more (3*J)) (J*(1+2*J)^2)))
  have h₁ := (le_max_right _ _).trans h₀
  exact ⟨M,h,le_max_left ..,(le_max_left ..).trans h₀,(le_max_left ..).trans h₁,
    (le_max_right ..).trans h₁⟩

lemma Controls.pos (a : Controls A J M) : 0 < M := by linarith [a.large,a.size.one]

lemma Controls.radius (a : Controls A J M) (p : Period) : side p.G/M ≤ side p.G/J/1000 := by
  have hj := a.size.pos
  rw [div_div,mul_comm J]
  exact div_le_div_of_nonneg_left (side_pos _).le (by positivity) a.large

lemma Controls.finite (a : Controls A J M) (b : Regular A p J) [Nonempty σ] :
    b.room.box.Physical M :=
  b.physical a.physical (by linarith [a.large,a.size.one])

def core (p : Period) (J : ℝ) := patch p.d 0 (side p.G/J/100)

abbrev block (r : Representation σ F) (a : Room A p J) : RegionBlock F ι where
  G := p.G
  E := Spins σ p.G
  π := r.π (cell p 0)
  d := p.d
  h := a.term
  B := atom A p
  inside := core p J
  W := ∑ k, r.seam a 0 k

lemma block_H (a : Room A p J) : (block r a).H = r.localH A (cell p 0) :=
  (r.local_decomposition a _).symm

lemma block_width (a : Regular A p J) (c : Controls A J M) :
    (block r a.room).width M ≤ side p.G/J/1000 := by
  have h : ‖p.d‖/M ≤ side p.G := by
    rw [div_le_iff₀ c.pos,mul_comm]
    have hh := mul_le_mul_of_nonneg_right
      (show 40*J ≤ M by linarith [c.large,c.size.pos]) (side_pos p.G).le
    change ‖disp p.line‖ ≤ _
    linarith [a.shape.diam p.shortest]
  change max (side p.G) (‖p.d‖/M)/M ≤ _
  rw [max_eq_left h]
  exact c.radius _

lemma admissible {r : Representation σ F} (hr : r.minimum A)
    (a : Regular A p J) (c : Controls A J M) (hl : 100*M ≤ side p.G/J) :
    (block r a.room).Admissible r.v M := by
  have hj := c.size.pos
  refine ⟨a.room.orbitals.increase (by linarith [c.large]),r.unit,?_,?_,?_,?_⟩
  · rw [block_H]
    exact hr.ground _
  · exact (star_sum ..).trans (Finset.sum_congr rfl fun k _ => r.seam_herm a.room 0 k)
  · exact (norm_sum_le ..).trans ((r.seam_total a 0).trans
      (mul_le_mul_of_nonneg_right c.surface (side_pos p.G).le))
  · intro i hi j hj'
    have hd : sep p.d 0 j ≤ side p.G/J/10 := by
      have he : sep p.d 0 i ≤ side p.G/J/100 := patch_iff.mp hi
      change sep p.d i j ≤ _ at hj'
      linarith [block_width r a c,a.room.grid.tri 0 i j,c.large]
    have he (k : Seam A p 0 J) := a.far (by linarith [c.large]) k hd
    exact ⟨Commute.sum_left _ _ _ fun k _ => r.seam_term a.room k (he k),
      fun i => Commute.sum_left _ _ _ fun k _ =>
        r.seam_atom a.room k (by linarith [he k]) i⟩

end Spin

end Holsm
