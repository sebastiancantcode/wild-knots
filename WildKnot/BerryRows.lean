module

public import WildKnot.LoopCharacter

@[expose] public section

/-!
# Comparing a fine mesh with adapted intervals

Each interval of the adapted partition receives one row of samples.
Clipping every mesh time to that interval preserves the mesh bound.
The second deformation contracts each row toward its initial point,
leaving the final endpoint available as the head of the next row.
Only the directions within a single adapted interval need to be
pairwise nonantipodal.
-/

namespace WildKnot.Berry
open unitInterval Set
noncomputable section

/-- Every pair of points in an adapted interval has nonantipodal directions. -/
def Adapted (q : Pairs) (a b : I) : Prop :=
  a ≤ b ∧ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, Adjacent (difference q u) (difference q v)

theorem adjacent_self {q : Pairs} (h : free q) (u : I) :
    Adjacent (difference q u) (difference q u) :=
  adjacent_of_dist (by rw [dist_self]; exact norm_pos_iff.mpr (difference_ne h u))

theorem amplitude_closed {l : List Vector} {x : Vector} (hx : x ≠ 0)
    (h₀ : l.head? = some x) (h₁ : l.getLast? = some x) (h : l.IsChain Adjacent) :
    amplitude l ≠ 0 := by
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp h₀
  cases l with
  | nil => simp [amplitude,project_trace hx]
  | cons y l =>
    rw [List.getLast?_cons_cons] at h₁
    obtain ⟨m,hm⟩ := List.getLast?_eq_some_iff.mp h₁
    rw [hm,← List.cons_append] at h ⊢
    exact amplitude_nonzero hx h

namespace Rows

def clip (a b t : I) : I := max a (min b t)

theorem clip_mem {a b : I} (h : a ≤ b) (t : I) : clip a b t ∈ Icc a b :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

theorem clip_dist {a b : I} (h : a ≤ b) (t u : I) :
    dist (clip a b t) (clip a b u) ≤ dist t u := by
  have hd := (LipschitzWith.projIcc (show a.val ≤ b.val from h)).dist_le_mul t.val u.val
  rw [NNReal.coe_one,one_mul] at hd
  exact hd

@[simp] theorem clip_zero (a b : I) : clip a b 0 = a := by
  rw [clip,min_eq_right (show (0:I) ≤ b from b.property.1),max_eq_left (show (0:I) ≤ a from a.property.1)]

@[simp] theorem clip_one {a b : I} (h : a ≤ b) : clip a b 1 = b := by
  rw [clip,min_eq_left (show b ≤ (1:I) from b.property.2),max_eq_right h]

@[simp] theorem clip_all (t : I) : clip 0 1 t = t := by
  rw [clip,min_eq_right (show t ≤ (1:I) from t.property.2),max_eq_right (show (0:I) ≤ t from t.property.1)]

def node (q : Pairs) (s a b : I) (i : ℕ) : Vector :=
  difference q (clip a b (σ s * time i q))

def row (n : ℕ) (q : Pairs) (s a b : I) : List Vector :=
  (List.range (n+1)).map (node q s a b)

def rows (n : ℕ) (q : Pairs) (s a : I) : List I → List Vector
  | [] => [difference q a]
  | b :: l => row n q s a b ++ rows n q s b l

variable {n : ℕ} {q : Pairs} {s a b : I}

theorem head_row : (row n q s a b).head? = some (difference q a) := by
  simp [row,List.head?_range,node,time_zero]

theorem last_row : (row n q s a b).getLast? = some (node q s a b n) := by
  simp [row,List.getLast?_range]

theorem head_rows (l : List I) : (rows n q s a l).head? = some (difference q a) := by
  cases l <;> simp [rows,List.head?_append,head_row]

theorem last_rows (l : List I) :
    (rows n q s a (l ++ [b])).getLast? = some (difference q b) := by
  induction l generalizing a with
  | nil => simp [rows,List.getLast?_append]
  | cons x xs ih =>
    rw [List.cons_append,rows,List.getLast?_append,ih]
    rfl

/-- During the first homotopy, any ordered cuts work. During the second
we use the adapted-interval hypothesis. -/
def Safe (q : Pairs) (s a b : I) : Prop := a ≤ b ∧ (s = 0 ∨ Adapted q a b)

theorem chain_row (h : free q) (hs : Safe q s a b) : (row n q s a b).IsChain Adjacent := by
  unfold row
  rw [List.isChain_iff_getElem]
  intro i _
  rw [List.getElem_map,List.getElem_map,List.getElem_range,List.getElem_range]
  rcases hs with ⟨hab,rfl|ha⟩
  · simp only [node,symm_zero,one_mul]
    exact adjacent_of_dist (close h ((clip_dist hab _ _).trans (time_dist h i)))
  exact ha.2 _ (clip_mem hab _) _ (clip_mem hab _)

theorem bridge (h : free q) (hn : 1 ≤ n * mesh q) (hs : Safe q s a b) :
    Adjacent (node q s a b n) (difference q b) := by
  rcases hs with ⟨hab,rfl|ha⟩
  · rw [node,symm_zero,one_mul,time_full hn,clip_one hab]
    exact adjacent_self h _
  exact ha.2 _ (clip_mem hab _) _ ⟨hab,le_rfl⟩

theorem chain_rows (h : free q) (hn : 1 ≤ n * mesh q) {l : List I}
    (hs : (a :: l).IsChain (Safe q s)) : (rows n q s a l).IsChain Adjacent := by
  induction l generalizing a with
  | nil => exact List.isChain_singleton _
  | cons b l ih =>
    obtain ⟨hab,hb⟩ := List.isChain_cons_cons.mp hs
    rw [rows]
    apply (chain_row h hab).append (ih hb)
    simpa [last_row,head_rows] using bridge h hn hab

theorem nonzero (h : free q) (hn : 1 ≤ n * mesh q) {l : List I}
    (hs : (0 :: l ++ [1]).IsChain (Safe q s)) :
    amplitude (rows n q s 0 (l ++ [1])) ≠ 0 := by
  have he : difference q 1 = difference q 0 := by rw [difference,difference,turn_end]
  exact amplitude_closed (difference_ne h 0) (head_rows _)
    ((last_rows _).trans (congrArg some he)) (chain_rows h hn hs)

theorem ordered_repeat (x : Vector) (n : ℕ) :
    ordered (List.replicate (n+1) x) = project x := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,ordered_cons,ih,project_sq]

theorem row_constant (x : Vector) (e : ∀ i, node q s a b i = x) (n : ℕ) :
    ordered (row n q s a b) = project x := by
  rw [row,show node q s a b = Function.const ℕ x from funext e,
    List.map_const,List.length_range,ordered_repeat]

theorem collapsed (a : I) (l : List I) :
    ordered (rows n q 1 a l) = ordered ((a :: l).map (difference q)) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    rw [rows,ordered_append,ih]
    rw [row_constant (difference q a) (by intro i; simp [node])]
    rfl

/-- Move the interior cuts monotonically in from the final endpoint. -/
def move (s a : I) : I := max (σ s) a

@[simp] theorem move_zero (a : I) : move 0 a = 1 := by
  rw [move,symm_zero,max_eq_left (show a ≤ 1 from a.property.2)]

@[simp] theorem move_one (a : I) : move 1 a = a := by
  rw [move,symm_one,max_eq_right (show 0 ≤ a from a.property.1)]

@[simp] theorem move_end (s : I) : move s 1 = 1 :=
  max_eq_right (show σ s ≤ (1:I) from (σ s).property.2)

theorem stationary (l : List I) :
    ordered (rows n q 0 1 (l.map (move 0))) = project (difference q 1) := by
  induction l with
  | nil => simp [rows]
  | cons a l ih =>
    rw [List.map_cons,move_zero,rows,ordered_append,ih,
      row_constant (difference q 1) (by
        intro i
        have h : clip 1 1 (time i q) = 1 := by
          exact max_eq_left (min_le_left _ _)
        simp [node,h]),project_sq]

theorem start (l : List I) (h : free q) (hn : 1 ≤ n * mesh q) :
    amplitude (rows n q 0 0 (l.map (move 0) ++ [1])) = value q := by
  have hu : row n q 0 0 1 = vertices n q := by
    unfold row vertices
    exact congrArg (fun f => (List.range (n+1)).map f) (funext fun i => by simp [node,sample])
  have he : difference q 1 = sample 0 q := by
    simp [sample,time_zero,difference,turn_end]
  have hc : (vertices n q ++ [difference q 1]) = vertices (n+1) q := by
    rw [vertices_add,full (full_mono h hn (Nat.le_succ _)),he]
  have H : ordered (rows n q 0 0 (l.map (move 0) ++ [1])) = ordered (vertices (n+1) q) := by
    rw [← hc,ordered_append,ordered_cons,ordered_nil,mul_one]
    cases l with
    | nil => simp [rows,hu,ordered_append]
    | cons b l =>
      rw [List.map_cons,List.cons_append,move_zero,rows,ordered_append,hu]
      have he' := stationary (q := q) (n := n) (l ++ [1])
      rw [List.map_append,List.map_singleton,move_zero] at he'
      rw [he']
  exact (congrArg Matrix.trace H).trans (value_eq h (full_mono h hn (Nat.le_succ _))).symm

theorem moving_safe (s : I) {l : List I} (hl : (0 :: l ++ [1]).IsChain (Adapted q)) :
    (0 :: l.map (move s) ++ [1]).IsChain (Safe q 0) := by
  rw [List.cons_append]
  apply List.IsChain.cons
  · have h : ((l ++ [1]).map (move s)).IsChain (Safe q 0) := by
      rw [List.isChain_map]
      exact hl.tail.imp fun x y h => ⟨max_le_max le_rfl h.1,.inl rfl⟩
    simpa only [List.map_append,List.map_singleton,move_end] using h
  · exact fun y _ => ⟨y.property.1,.inl rfl⟩

theorem shrinking_safe (s : I) {l : List I} (hl : (0 :: l ++ [1]).IsChain (Adapted q)) :
    (0 :: l ++ [1]).IsChain (Safe q s) :=
  hl.imp fun _ _ h => ⟨h.1,.inr h⟩

end Rows
end
end WildKnot.Berry
