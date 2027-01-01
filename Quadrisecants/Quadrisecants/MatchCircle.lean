import Quadrisecants.DoubleCircle
import Quadrisecants.ArcSector

/-! Matching two decompositions of the circle into complementary arcs. -/

namespace Quadrisecants.Double

open Set Metric
open scoped unitInterval

variable {p q p' q' : I → ↥S}

private theorem glue (hp : Continuous p) (hq : Continuous q)
    (ip : Function.Injective p) (iq : Function.Injective q)
    (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (hc : range p ∪ range q = univ) (hd : range p ∩ range q = {p 0,p 1})
    (hp' : Continuous p') (hq' : Continuous q')
    (h0' : p' 0 = q' 0) (h1' : p' 1 = q' 1) :
    ∃ f : ↥S → ↥S, Continuous f ∧ (∀ t, f (p t) = p' t) ∧ ∀ t, f (q t) = q' t := by
  have agree (s t : I) (he : p s = q t) : p' s = q' t := by
    have hm : p s ∈ range p ∩ range q := ⟨⟨s,rfl⟩, ⟨t,he.symm⟩⟩
    rw [hd, mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with e | e
    · rw [ip e, iq (he.symm.trans (e.trans h0)), h0']
    · rw [ip e, iq (he.symm.trans (e.trans h1)), h1']
  let a : I ⊕ I → ↥S := Sum.elim p q
  let b : I ⊕ I → ↥S := Sum.elim p' q'
  have surj : Function.Surjective a := by
    intro z
    rcases hc.symm.subset (mem_univ z) with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact ⟨.inl s, rfl⟩
    · exact ⟨.inr s, rfl⟩
  have fiber : ∀ i j, a i = a j → b i = b j := by
    rintro (s|s) (t|t) e
    · exact congrArg p' (ip e)
    · exact agree s t e
    · exact (agree t s e.symm).symm
    · exact congrArg q' (iq e)
  have ha : Topology.IsQuotientMap a :=
    .of_surjective_continuous surj (hp.sumElim hq)
  choose r hr using surj
  let f := b ∘ r
  have eval (i) : f (a i) = b i := fiber _ _ (hr (a i))
  refine ⟨f, ?_, fun t ↦ eval (.inl t), fun t ↦ eval (.inr t)⟩
  rw [ha.continuous_iff]
  exact (hp'.sumElim hq').congr fun i ↦ (eval i).symm

theorem match_arcs (hp : Continuous p) (hq : Continuous q)
    (ip : Function.Injective p) (iq : Function.Injective q)
    (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (hc : range p ∪ range q = univ) (hd : range p ∩ range q = {p 0,p 1})
    (hp' : Continuous p') (hq' : Continuous q')
    (ip' : Function.Injective p') (iq' : Function.Injective q')
    (h0' : p' 0 = q' 0) (h1' : p' 1 = q' 1)
    (hc' : range p' ∪ range q' = univ) (hd' : range p' ∩ range q' = {p' 0,p' 1}) :
    ∃ h : ↥S ≃ₜ ↥S, (∀ t, h (p t) = p' t) ∧ ∀ t, h (q t) = q' t := by
  obtain ⟨f, cf, fp, fq⟩ := glue hp hq ip iq h0 h1 hc hd hp' hq' h0' h1'
  obtain ⟨g, cg, gp, gq⟩ := glue hp' hq' ip' iq' h0' h1' hc' hd' hp hq h0 h1
  have left : Function.LeftInverse g f := by
    intro z
    rcases hc.symm.subset (mem_univ z) with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · rw [fp, gp]
    · rw [fq, gq]
  have right : Function.RightInverse g f := by
    intro z
    rcases hc'.symm.subset (mem_univ z) with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · rw [gp, fp]
    · rw [gq, fq]
  exact ⟨⟨⟨f,g,left,right⟩,cf,cg⟩, fp, fq⟩

/-- A chord with endpoints interior to one arc leaves a connected set
approaching both arc endpoints along the complementary arc. -/
theorem opposite_sector (hq : Continuous q) (ip : Function.Injective p)
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) (hd : range p ∩ range q = {p 0,p 1})
    {s t : I} (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    ∃ C : Set ℂ, IsPreconnected C ∧
      C ⊆ ball (0 : ℂ) 1 \ segment ℝ (p s : ℂ) (p t : ℂ) ∧
      (p 0 : ℂ) ∈ closure C ∧ (p 1 : ℂ) ∈ closure C := by
  let a : I → ℂ := fun u ↦ q u
  have ca : Continuous a := hq.subtype_val
  have sub : range a ⊆ sphere 0 1 := by
    rintro _ ⟨u, rfl⟩
    exact (q u).property
  have avoid {u : I} (h : 0 < u) (h' : u < 1) : (p u : ℂ) ∉ range a := by
    rintro ⟨v, e⟩
    have hm : p u ∈ range p ∩ range q := ⟨⟨u,rfl⟩, ⟨v,Subtype.ext e⟩⟩
    rw [hd, mem_insert_iff, mem_singleton_iff] at hm
    exact hm.elim (fun e ↦ h.ne' (ip e)) (fun e ↦ h'.ne (ip e))
  have ne : (p s : ℂ) ≠ (p t : ℂ) := fun e ↦ hst.ne (ip (Subtype.ext e))
  obtain ⟨C, hC, hsub, hcl⟩ := arc_sector (p s).property (p t).property ne
    (isCompact_range ca) (isPreconnected_range ca) sub
    (avoid hs (hst.trans ht)) (avoid (hs.trans hst) ht)
  refine ⟨C, hC, hsub, hcl ⟨0, ?_⟩, hcl ⟨1, ?_⟩⟩
  · rw [h0]
  · rw [h1]

end Quadrisecants.Double
