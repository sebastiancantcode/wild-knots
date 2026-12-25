module

public import WildKnot.TubeLiftStrip

@[expose] public section

/-!
# A finite embedded clasp diagram in the covering strip

The vertical seam is at x = 50 modulo 100. The three strands there
are oriented right, left, right. Corner coordinates include the miter
directions used to thicken the diagram. A finite certificate checks
that distinct strips are disjoint except for intended common faces.
-/

open unitInterval

namespace WildKnot.Clasp
open Miter Standard
noncomputable section

def vertex : ℕ → Vertex
  | 0 => ⟨-30,-20,0,-1,1⟩
  | 1 => ⟨-30,0,0,-1,1⟩
  | 2 => ⟨10,0,0,-1,1⟩
  | 3 => ⟨10,20,0,-1,-1⟩
  | 4 => ⟨-80,20,0,1,-1⟩
  | 5 => ⟨-80,10,-5,1,-1⟩
  | 6 => ⟨-100,10,-5,0,-1⟩
  | 7 => ⟨-110,10,5,1,-1⟩
  | 8 => ⟨-110,-10,5,1,1⟩
  | 9 => ⟨-80,-10,-5,0,1⟩
  | 10 => ⟨-20,-10,-5,1,1⟩
  | 11 => ⟨-20,-20,-5,1,1⟩
  | _ => ⟨70,-20,0,-1,1⟩

def edge (i : Fin 12) : Edge := ⟨vertex i.val,vertex (i.val+1)⟩

def moved (v : Vertex) (k : ℤ) : Vertex := {v with x := v.x + 100*k}

def slide (e : Edge) (k : ℤ) : Edge := ⟨moved e.s k,moved e.t k⟩

def matching (i j : Fin 12) (k : ℤ) : Prop :=
  let e := edge i
  let d := slide (edge j) k
  e.apart d ∨
    (i.val = (j.val:ℤ) + 12*k ∧ e = d) ∨
    ((i.val:ℤ)+1 = (j.val:ℤ) + 12*k ∧ e.t = d.s) ∨
    ((i.val:ℤ) = (j.val:ℤ) + 12*k+1 ∧ e.s = d.t)

instance (i j : Fin 12) (k : ℤ) : Decidable (matching i j k) := by
  unfold matching
  infer_instance

theorem edge_bounds : ∀ i : Fin 12,
    (edge i).good ∧ -111 ≤ (edge i).lo Vertex.x ∧ (edge i).hi Vertex.x ≤ 71 ∧
    -21 ≤ (edge i).lo Vertex.y ∧ (edge i).hi Vertex.y ≤ 21 ∧
    -6 ≤ (edge i).lo Vertex.z ∧ (edge i).hi Vertex.z ≤ 6 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem certificate : ∀ i j : Fin 12, ∀ t : Fin 3,
    matching i j ((t.val:ℤ)-1) ∧ (slide (edge j) ((t.val:ℤ)-1)).good := by
  decide +kernel

theorem spec (i j : Fin 12) {k : ℤ} (lo : -1 ≤ k) (hi : k ≤ 1) :
    matching i j k ∧ (slide (edge j) k).good := by
  let t : Fin 3 := ⟨(k+1).toNat, by omega⟩
  have e : (t.val : ℤ) - 1 = k := by unfold t; simp only; omega
  exact e ▸ certificate i j t

theorem box (i : Fin 12) (t : I) (p : Disk) :
    let v := (edge i).atDisk t p
    (-111 ≤ v.x ∧ v.x ≤ 71) ∧ (-21 ≤ v.y ∧ v.y ≤ 21) ∧ (-6 ≤ v.z ∧ v.z ≤ 6) := by
  obtain ⟨h,h₁,h₂,h₃,h₄,h₅,h₆⟩ := edge_bounds i
  obtain ⟨a,b⟩ := Edge.x_bounds h t p
  obtain ⟨c,d⟩ := Edge.y_bounds h t p
  obtain ⟨e,f⟩ := Edge.z_bounds (edge i) t p
  exact ⟨⟨le_trans (by exact_mod_cast h₁) a, le_trans b (by exact_mod_cast h₂)⟩,
    ⟨le_trans (by exact_mod_cast h₃) c, le_trans d (by exact_mod_cast h₄)⟩,
    ⟨le_trans (by exact_mod_cast h₅) e, le_trans f (by exact_mod_cast h₆)⟩⟩

theorem slide_eq (e : Edge) (k : ℤ) (t : I) (p : Disk) :
    (slide e k).atDisk t p =
      {e.atDisk t p with x := (e.atDisk t p).x + 100*(k:ℝ)} := by
  unfold Edge.atDisk interp
  simp only [slide,moved,Vertex.atDisk]
  congr 1
  simp only [blend,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  ring

def time (i : Fin 12) (t : I) : ℝ := ((i.val:ℝ)+t.val)/12

theorem coincidence {i j : Fin 12} {k : ℤ} {p q : Disk} {t u : I}
    (lo : -1 ≤ k) (hi : k ≤ 1)
    (h : (edge i).atDisk t p = (slide (edge j) k).atDisk u q) :
    time i t = time j u + k ∧ p = q := by
  have hg := (edge_bounds i).1
  obtain ⟨hc,hd⟩ := spec i j lo hi
  rcases hc with ha | ⟨hi,he⟩ | ⟨hi,he⟩ | ⟨hi,he⟩
  · exact (Edge.not_apart hg hd h ha).elim
  · rw [← he] at h
    obtain ⟨rfl,hp⟩ := Edge.injective hg h
    have hx : (i.val:ℝ) = j.val + 12*(k:ℝ) := by exact_mod_cast hi
    exact ⟨by unfold time; linarith, hp⟩
  · obtain ⟨rfl,rfl,hp⟩ := Edge.touching hg hd he h
    have hx : (i.val:ℝ) + 1 = j.val + 12*(k:ℝ) := by exact_mod_cast hi
    exact ⟨by unfold time; simp only [Set.Icc.coe_one, Set.Icc.coe_zero]; linarith,hp⟩
  · obtain ⟨rfl,rfl,hp⟩ := Edge.touching hd hg he.symm h.symm
    have hx : (i.val:ℝ) = j.val + 12*(k:ℝ) + 1 := by exact_mod_cast hi
    exact ⟨by unfold time; simp only [Set.Icc.coe_one, Set.Icc.coe_zero]; linarith,hp.symm⟩

end
end WildKnot.Clasp
