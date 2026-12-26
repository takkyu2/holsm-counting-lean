module

public import Holsm.Chart
public import Holsm.Row

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Box

def centers (b : Box) (J : ℝ) := patch b.d 0 (b.radius J)

/-- Microscopic seam decomposition. Every term of the seam meets at most J
of the target Hamiltonian terms. Exterior and seam can act on the auxiliary
degrees of freedom. -/
def Seam (b : Box) (s : Source) (J : ℝ) (φ : Op b.E →⋆ₐ[ℂ] Op s.E) :=
  ∃ (Z : Op s.E) (m : ℕ) (w : Fin m → Op s.E),
    s.K = φ b.H + Z + ∑ i, w i ∧ (∀ A, Commute Z (φ A)) ∧
    (∑ i, ‖w i‖) ≤ J*side b.G ∧
    (∀ i, ∃ S : Finset b.G, (S.card:ℝ) ≤ J ∧ ∀ j ∉ S, Commute (w i) (φ (b.h j))) ∧
    ∀ i, ∀ j ∈ patch b.d 0 (3*b.radius J),
      Commute (w i) (φ (b.h j)) ∧ Commute (w i) (φ (b.n j))

/-- For each fixed torus and all sufficiently large auxiliary systems one
can place the same piece of the lattice at every sampled anchor. -/
def Fits (b : Box) (N : BulkNet) (J : ℝ) :=
  ∀ᶠ i in atTop, ∃ f : b.G → (N.src i).G, Chart b.d (N.src i).d f (b.radius J) ∧
    ∀ x ∈ (N.src i).inside, ∃ φ : Op b.E →⋆ₐ[ℂ] Op (N.src i).E, b.Seam (N.src i) J φ ∧
      ∀ j ∈ patch b.d 0 (2*b.radius J), φ (b.n j) = (N.src i).n (x+f j)

variable {b : Box} {s : Source} {N : BulkNet} {J T C ε r α c r₀ : ℝ}
variable {φ : Op b.E →⋆ₐ[ℂ] Op s.E} {f : b.G → s.G} {x : s.G} {z : b.G}

lemma Physical.jpos (p : b.Physical J) : 0 < J := p.micro.grid.jpos
lemma Physical.radius_pos (p : b.Physical J) : 0 < b.radius J := div_pos (side_pos _) p.jpos

def modes (p : b.Physical J) (r α : ℝ) (w : Band ε) :=
  packetOp p.pos.1 b.d b.n r α w

lemma Physical.bound (p : b.Physical J) (r α : ℝ) (w : Band ε) (z : b.G) :
    ‖modes p r α w z‖ ≤ 4*w.C := selected_norm p.pos.1 r α w (packet_herm p.micro r z)

lemma Physical.many (p : b.Physical J) (h : 1 ≤ b.radius J) :
    vol b.G/J^3 ≤ ((b.centers J).card:ℝ) := by
  have hj := p.jpos
  refine le_trans ?_ (p.micro.grid.lower 0 (b.radius J) h p.regular)
  rw [radius,div_pow,side_sq]
  exact le_of_eq (by field_simp)

lemma Seam.power_diff (a : b.Seam s J φ) (p : b.Physical J) {J' : ℝ} (v : Realized s J')
    (hg : Chart b.d s.d f (b.radius J))
    (he : ∀ j ∈ patch b.d 0 (2*b.radius J), φ (b.n j) = s.n (x+f j))
    (hz : z ∈ b.centers J)
    (ht : 0 < T) (hc : 0 < C) (hj : timeBound jet T C 0) (w : Band ε)
    (hr : r ∈ Ioc (0:ℝ) 1) (ha : α ∈ Ioc (0:ℝ) 1)
    (hd : jetReach J T ≤ r*b.radius J) :
    ‖φ (modes p r α w z) - packetOp v.pos.1 s.d s.n r α w (x+f z)‖ ≤
      wallError J T C w.C * tail r (b.radius J) := by
  obtain ⟨Z,m,u,hk,hZ,hu,_,hs⟩ := a
  have hh := (reach_width p.jpos ht hr hd).1
  have hq := hg.bundle_eq p.micro.grid v.micro.grid hr.1 hh hz he
  unfold packetOp
  rw [← hq]
  apply p.micro.packet_diff φ v.pos.1 hk hZ ((norm_sum_le ..).trans hu) ht hc hj w hr ha hd
  intro i hi
  have hw : i ∈ patch b.d 0 (3*b.radius J) := by
    change sep b.d z i ≤ 2*b.radius J at hi
    exact patch_iff.mpr (by linarith [patch_iff.mp hz,p.micro.grid.tri 0 z i])
  exact ⟨Commute.sum_left _ _ _ fun j _ => (hs j i hw).1,
    Commute.sum_left _ _ _ fun j _ => (hs j i hw).2⟩

end Box

end Holsm
