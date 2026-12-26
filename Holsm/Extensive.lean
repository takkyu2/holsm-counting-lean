module

public import Holsm.Steps
public import Holsm.Seed

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Module

namespace Holsm

/-- Uniform in *all* compatible periodic targets. No optical or phase
assumption on any eigenstate of the physical torus. -/
def ManyStates (N : BulkNet) (J d e s A r₀ : ℝ) :=
  0 < d ∧ d < e ∧ 0 < s ∧ 0 < A ∧ r₀ ∈ Ioc (0:ℝ) 1 ∧
  ∀ (b : Box), b.Physical J → b.Fits N J →
    ∀ r ∈ Ioc (0:ℝ) r₀, A ≤ side b.G*r^4 →
    ∃ q : ℤ, Real.exp (s*vol b.G*r^3) ≤ b.sectorCount q (d*vol b.G*r^4) (e*vol b.G*r^4)

/-- Finite-size extensive state count: the seed and all excitations live in
one exact integer charge sector. -/
theorem extensive_count (N : BulkNet) (hb : N.Bottom) (hi : N.Interior)
    {J : ℝ} (hj : 0 < J) : ∃ d e s A r₀, ManyStates N J d e s A r₀ := by
  obtain ⟨I,K,γ,l,ρ,a⟩ := N.common_scales
  obtain ⟨_,hl,hu,_⟩ := ratio_spec a.cal.one
  obtain ⟨w⟩ := Band.exists hl hu
  obtain ⟨α,ha,c,r₀,hc,hr₀,h⟩ := a.bright hb hi w
  obtain ⟨T,C,ht,hC,hf⟩ := jet_time
  obtain ⟨u⟩ := Stop.exists hj
  let R := packetRow J T C w.C
  let S := c/(4*J^3)
  have hR : 0 < R := mul_pos (rowCost_pos hj ht hC w.fast.1) (by positivity)
  have hS : 0 < S := by unfold S; positivity
  have ha' := w.win.1
  have hb' := ha'.trans_le w.win.2.1
  obtain ⟨κ,D,hκ,hD,hm⟩ := steps ha' hb' hj hR hS
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨κ*w.a/2,2*κ*w.b,κ/2*Real.log 2,max D (Box.threshold J T C w.C u.C c),
    r₀,by positivity,?_,by positivity,by positivity,hr₀,?_⟩
  · linarith [mul_le_mul_of_nonneg_left w.win.2.1 hκ.le,mul_pos hκ ha']
  intro b p g r hr hL
  obtain ⟨hD',hL'⟩ := max_le_iff.mp hL
  have hrr : r ∈ Ioc (0:ℝ) 1 := ⟨hr.1,hr.2.trans hr₀.2⟩
  obtain ⟨q,v,hne,hv,hs⟩ := Box.seed p g hb u ht hC hf w h hc hr hr₀.2 ha hL'
  have ym := hm (side b.G) (vol b.G) r (side_one _) (side_sq _) hrr hD'
  have ht' (z : b.G) : transfer b.H (Box.modes p r α w z) (Icc (w.a*r) (w.b*r)) :=
    selected_raises p.pos.1 hr.1 α w _
  have hw (z : b.G) (y : b.E) (hy : y ∈ sector b.Q q) :
      Box.modes p r α w z y ∈ sector b.Q q := sector_map (p.preserve r α w z) hy
  exact ⟨q,extensive_pack p.pos ha' hr.1 hR ht'
    (p.micro.packet_row hrr ha ht hC hf w) hw hv hne hs ym⟩

end Holsm
