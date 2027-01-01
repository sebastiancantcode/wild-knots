import Quadrisecants.SeparatorMass

/-! If a connected set joins the two sides, the selected component
meets that set. No separation theorem for embedded surfaces is used. -/
namespace Quadrisecants.Separator
open Set Filter Finsupp
open scoped Topology
noncomputable section

variable {X I M : Type*} [TopologicalSpace X]
  {A B K U : Set X} {W : I → Set X} {p q : X}

theorem ConstantOnPieces.open_part {a : X → M} (h : ConstantOnPieces A a)
    (o : IsOpen A) (P : M → Prop) : IsOpen {x | x ∈ A ∧ P (a x)} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hp⟩
  filter_upwards [o.mem_nhds hx,h x hx] with y hy e
  exact ⟨hy,e.symm ▸ hp⟩

variable [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]

theorem Band.select (b : Band A B W) (sub : A ⊆ U) (ext : IsPreconnected Uᶜ)
    (pc : IsPreconnected K) (hp : p ∈ K) (hq : q ∈ K)
    (inside : p ∈ A) (outside : q ∉ U) :
    ∃ C D : Set X, IsOpen C ∧ IsOpen D ∧ p ∈ C ∧ C ⊆ U ∧ C ∪ D = univ ∧
      ∃ i, C ∩ D = W i ∧ (W i ∩ K).Nonempty := by
  classical
  have out : Uᶜ ⊆ B := fun x hx => (b.cover x).resolve_left (fun h => hx (sub h))
  obtain ⟨a,d,ha,hd,e⟩ := coordinates b
  obtain ⟨i,neq⟩ := different b ha hd e inside (out outside)
  let P (v : I →₀ ℤ) := v i = a p i
  let C := {x | x ∈ A ∧ P (a x)} ∪ {x | x ∈ B ∧ P (d x)}
  let D := {x | x ∈ A ∧ ¬ P (a x)} ∪ {x | x ∈ B ∧ ¬ P (d x)}
  have oc : IsOpen C := (ha.open_part b.left P).union (hd.open_part b.right P)
  have od : IsOpen D := (ha.open_part b.left (fun v => ¬ P v)).union
    (hd.open_part b.right (fun v => ¬ P v))
  have cp : p ∈ C := Or.inl ⟨inside,rfl⟩
  have dq : q ∈ D := Or.inr ⟨out outside,Ne.symm neq⟩
  have cu : C ⊆ U := by
    rintro x (⟨h,_⟩|⟨_,h⟩)
    · exact sub h
    by_contra hx
    exact neq (h.symm.trans (congrArg (· i) (hd.eq ext out hx outside)))
  have all : C ∪ D = univ := by
    ext x
    simp only [C,D,mem_union,mem_ofPred_eq,mem_univ,iff_true]
    rcases b.cover x with h|h <;> tauto
  have both : C ∩ D ⊆ W i := by
    intro x hx
    have z : x ∈ A ∩ B ∧ a x i ≠ d x i := by
      rcases hx with ⟨(⟨l,s⟩|⟨l,s⟩),(⟨r,t⟩|⟨r,t⟩)⟩
      · exact (t s).elim
      · exact ⟨⟨l,r⟩,fun u => t (u.symm.trans s)⟩
      · exact ⟨⟨r,l⟩,fun u => t (u.trans s)⟩
      · exact (t s).elim
    obtain ⟨j,hj⟩ := (b.split x).mp z.1
    by_cases ij : i = j
    · exact ij.symm ▸ hj
    exact (z.2 (by rw [e j x hj,Finsupp.add_apply,single_eq_of_ne ij,zero_add])).elim
  obtain ⟨x,hx,hc,hd'⟩ := pc C D oc od ((subset_univ K).trans all.symm.subset)
    ⟨p,hp,cp⟩ ⟨q,hq,dq⟩
  have hi := both ⟨hc,hd'⟩
  refine ⟨C,D,oc,od,cp,cu,all,i,Subset.antisymm both ?_,x,hi,hx⟩
  intro y hy
  have s : W i ⊆ A ∩ B := fun z hz => (b.split z).mpr ⟨i,hz⟩
  have u := ha.eq (b.connected i) (s.trans inter_subset_left) hy hi
  have v := hd.eq (b.connected i) (s.trans inter_subset_right) hy hi
  have h := s hy
  simp only [C,D,mem_inter_iff,mem_union,mem_ofPred_eq,u,v,h.1,h.2,true_and]
  exact ⟨hc.imp And.right And.right,hd'.imp And.right And.right⟩

end
end Quadrisecants.Separator
