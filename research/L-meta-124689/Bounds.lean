/- Partial research for L-meta-124689: bounds only, not the exact value requested by the desk.
Generic search proof adapted from the checked V_meta_124688__k13 auxiliary development. -/
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124688__k13_aux
def q1s7 (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)
def qqm (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := q1s7 packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)
def q113 (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start
theorem qk9 {start count i : Nat} {check : Nat → Bool}
    (h : q113 start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && q113 (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)
theorem qa6 {start left right : Nat} {check : Nat → Bool}
    (a : q113 start left check = true)
    (b : q113 (start + left) right check = true) :
    q113 start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && q113 (start + 1) (left + right) check) = true
    change (check start && q113 (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩
def q10w (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token
def q128 (base : List Nat) (fuel remNot token : Nat) :
    (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, remNot, q10w base token, [])
def qsc (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws
def qp3 (mask token : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
    Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, remNot, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      let nextRem := if op == 2 then remNot - 1 else remNot
      some (fuel - 1, nextRem, qsc w rest, (w, x, y) :: history)
def q12n (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep
def q11u (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed
def qnh (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (q11u mask stock seen word)) words) []
def qet (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then q11u mask stock (q11u mask stock seen a) b else seen))
    history start
def qln (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  qet mask stock history (qnh mask stock words)
def q1cp (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask
def qxn (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if q1cp mask word then count + 1 else count) words
def qq6 (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w
def qb0 (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  qq6 mask bank a && qq6 mask bank b && (w == a &&& b || w == a ||| b)
def qf2 (mask : Nat) (bank : List Nat) (w a : Nat) : Bool :=
  qq6 mask bank a && (w == mask ^^^ a)
def qdd (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : (List Nat × Nat) :=
  List.rec (motive := fun _ => List Nat → (List Nat × Nat)) (fun _ => ([], 0))
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !qq6 mask bank v then
        if qb0 mask bank v (a &&& mask) (b &&& mask) then
          let r := next (v :: bank)
          (v :: r.1, r.2)
        else if qf2 mask bank v (a &&& mask) then
          let r := next (v :: bank)
          (v :: r.1, r.2 + 1)
        else next bank
      else next bank) recipes bank
def qjf (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) : Bool :=
  let (boundNb, mask, stock, lower, goal) := bound
  let (fuel, remNot, ws, history) := state
  (remNot ≤ boundNb) && (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - qxn mask ws
     if remaining < lower then
       let start := qnh mask stock ws
       if start.length + remaining < lower then
         let needed := qet mask stock history start
         if needed.length + remaining < lower then
           let r := qdd mask needed history.reverse stock
           (r.2 + remNot ≤ boundNb) && (r.1.length + remaining < lower) &&
             ws.all (fun w => qq6 mask (r.1 ++ stock) (w &&& mask))
         else false
       else false
     else false)
def qlt (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => qjf target state bound || later) bounds
def qfo (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank
def qis (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a b, qfo mask bank a ∧ qfo mask bank b ∧
    (out = a &&& b ∨ out = a ||| b)
def qom (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a, qfo mask bank a ∧ out = mask ^^^ a
def q13z (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  qom mask bank out ∨ qis mask bank out
def qmf (mask : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | _, [] => True
  | 0, w :: ws => qis mask roots w ∧ qmf mask (w :: roots) 0 ws
  | nb + 1, w :: ws =>
      (qis mask roots w ∧ qmf mask (w :: roots) (nb + 1) ws) ∨
      (qom mask roots w ∧ qmf mask (w :: roots) nb ws)
def q1rn (nb mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, qmf mask roots nb values →
    qfo mask (values ++ roots) target → minimum ≤ values.length
def q1rq (bounds : List (Nat × Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, q1rn bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1
theorem qj9 (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp
theorem q9l {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, qfo mask big x)
    (av : qfo mask small w) : qfo mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h
theorem qah {mask : Nat} {roots values : List Nat} {nb1 nb2 : Nat}
    (hle : nb1 ≤ nb2) (h : qmf mask roots nb1 values) :
    qmf mask roots nb2 values := by
  induction values generalizing roots nb1 nb2 with
  | nil => trivial
  | cons w ws ih =>
    cases nb1 with
    | zero =>
      cases nb2 with
      | zero => exact h
      | succ nb2 => exact Or.inl ⟨h.1, ih (Nat.zero_le _) h.2⟩
    | succ nb1 =>
      cases nb2 with
      | zero => omega
      | succ nb2 =>
        rcases h with ⟨gm, tl⟩ | ⟨gn, tl⟩
        · exact Or.inl ⟨gm, ih hle tl⟩
        · exact Or.inr ⟨gn, ih (by omega) tl⟩
theorem q96 {nb mask : Nat} {roots : List Nat} {target m1 m2 : Nat}
    (hle : m1 ≤ m2) (h : q1rn nb mask roots target m2) :
    q1rn nb mask roots target m1 :=
  fun values build hit => Nat.le_trans hle (h values build hit)
theorem qlv {bound : (Nat × Nat × List Nat × Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)}
    (old : q1rq bounds)
    (new : q1rn bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1) :
    q1rq (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h
def q13w (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j
theorem qr5 {m n nb : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, qfo n bank (f v))
    {values : List Nat} (h : qmf m roots nb values) :
    qmf n bank nb (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, qfo n bank (f v))
      (h : qfo m roots v) : qfo n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  have stepSup {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, qfo n bank (f u)) :
      ∀ w ∈ v :: roots, qfo n (f v :: bank) (f w) := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact q9l (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (src _ hw)
  have mapMono {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, qfo n bank (f u))
      (gm : qis m roots v) : qis n bank (f v) := by
    rcases gm with ⟨a, b, ha, hb, eq | eq⟩
    · exact ⟨f a, f b, av src ha, av src hb, Or.inl (eq ▸ meet a b)⟩
    · exact ⟨f a, f b, av src ha, av src hb, Or.inr (eq ▸ join a b)⟩
  have mapNot {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, qfo n bank (f u))
      (gn : qom m roots v) : qom n bank (f v) := by
    rcases gn with ⟨a, ha, eq⟩
    exact ⟨f a, av src ha, eq ▸ invert a⟩
  induction values generalizing roots bank nb with
  | nil => trivial
  | cons v vs ih =>
    cases nb with
    | zero =>
      exact ⟨mapMono supply h.1, ih (stepSup supply) h.2⟩
    | succ nb =>
      rcases h with ⟨gm, tl⟩ | ⟨gn, tl⟩
      · exact Or.inl ⟨mapMono supply gm, ih (stepSup supply) tl⟩
      · exact Or.inr ⟨mapNot supply gn, ih (stepSup supply) tl⟩
theorem qy1 {m n nb : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, qfo n bank (f v))
    (bound : q1rn nb n bank (f goal) minimum) :
    q1rn nb m roots goal minimum := by
  intro values build hit
  suffices qfo n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (qr5 f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact q9l (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)
theorem qhh {mask nb : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, qfo mask big w) (build : qmf mask small nb values) :
    qmf mask big nb values := by
  simpa using qr5 id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply build
theorem qlj {nb mask goal minimum : Nat} {old new : List Nat}
    (lower : q1rn nb mask old goal minimum) (supply : ∀ w ∈ new, qfo mask old w) :
    q1rn nb mask new goal minimum := by
  apply qy1 id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower
def qrd (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask
def q1la (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b
theorem qk1 (d : Bool) (a b : Nat) : q1la d a b = q1la d b a := by
  cases d <;> simp [q1la, Nat.land_comm, Nat.lor_comm]
variable {mask : Nat} {target : Nat}
def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ qrd mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ qrd mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ qrd mask a ∧ qrd mask b ∧ a ≠ b ∧
      q1la d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (q1la d a b) U))
theorem LiveWord.stop {target : Nat} (hp : qrd mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qrd mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : qrd mask a) (hb : qrd mask b) (hab : a ≠ b)
    (hfresh : q1la d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (q1la d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : qrd mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qrd mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : qrd mask a) (hb : qrd mask b) (hab : a ≠ b)
      (hfresh : q1la d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (q1la d a b) U)),
      motive k t (insert (q1la d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)
theorem qcz {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, qrd mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
theorem qkl {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : q1la d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩
def q1ix (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬qrd mask w
def qja (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  ∃ a ∈ ws, qrd mask a ∧ w = mask ^^^ a
def qel (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ qrd mask a ∧ qrd mask b ∧
    a ≠ b ∧ out = q1la d a b
theorem qlw {w : List Nat} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : q1ix mask w z ∨ qel mask w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + 1 ∧ LiveWord mask target k' t S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := qcz h z hm
      rcases hz with hr | ⟨d, a, b, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (q1la d a b)
        have ht : LiveWord mask target k t (insert (q1la d a b) U) := by
          simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : q1la d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, LiveWord.binary pa pb hab hf ht,
          by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
theorem qmw {w : List Nat} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : q1ix mask w z ∨ qja mask w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k + 1 ∧ t' ≤ t + 1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := qcz h z hm
      rcases hz with hr | ⟨a, ha, hp', eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (mask ^^^ a)
        have ht : LiveWord mask target k t (insert (mask ^^^ a) U) := by
          simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, Nat.le_refl _, LiveWord.unary hp' hf ht,
          by simpa using And.intro ha hu⟩
  · refine ⟨k, t, S, by omega, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
def q1r1 (mask word : Nat) : Prop := word &&& mask = word
theorem q8l {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, q1r1 mask w) (aw : qfo mask bank word) :
    q1r1 mask word := by
  rcases aw with rfl | rfl | hw
  · simp [q1r1]
  · simp [q1r1]
  · exact all _ hw
theorem qta {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, q1r1 mask w) (g : q13z mask bank out) :
    q1r1 mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have ma := q8l all ha
    unfold q1r1 at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := q8l all ha
    have mb := q8l all hb
    simp only [q1r1] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := q8l all ha
    have mb := q8l all hb
    unfold q1r1 at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all
theorem qbe {bank : List Nat}
    (all : ∀ w ∈ bank, q1r1 mask w) (d : Bool) {a b : Nat}
    (ha : qfo mask bank a) (hb : qfo mask bank b) :
    q1ix mask bank (q1la d a b) ∨ qel mask bank (q1la d a b) := by
  have c0 : q1ix mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : q1ix mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : qfo mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ qrd mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := q8l all ha
  have mb : b &&& mask = b := q8l all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [qk1]
    cases d
    · exact Or.inl (by simpa [q1la] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [q1la, hz] using c0)
      · exact Or.inl (by simpa [q1la, hm] using cm)
      · exact Or.inl (by simpa [q1la, q1ix] using (Or.inl hv : q1ix mask bank b))
  · rw [hma, qk1]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [q1la, hz] using c0)
      · exact Or.inl (by simpa [q1la, hm] using cm)
      · exact Or.inl (by simpa [q1la, mb, q1ix] using (Or.inl hv : q1ix mask bank b))
    · exact Or.inl (by simpa [q1la, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [q1la] using c0)
    · exact Or.inl (by simpa [q1la, q1ix] using (Or.inl ha' : q1ix mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [q1la, ma, q1ix] using (Or.inl ha' : q1ix mask bank a))
    · exact Or.inl (by simpa [q1la, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [q1la, q1ix] using (Or.inl ha' : q1ix mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩
theorem q69 {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, q1r1 mask w) (gate : qis mask bank out) :
    q1ix mask bank out ∨ qel mask bank out := by
  rcases gate with ⟨a, b, ha, hb, h | h⟩
  · subst out; exact qbe all false ha hb
  · subst out; exact qbe all true ha hb
theorem q9a {bank : List Nat} {out : Nat}
    (gate : qom mask bank out) :
    q1ix mask bank out ∨ qja mask bank out := by
  have c0 : q1ix mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : q1ix mask bank mask := Or.inr fun h => h.2 rfl
  rcases gate with ⟨a, ha, rfl⟩
  by_cases zh : a = 0
  · subst zh; exact Or.inl (by simpa using cm)
  by_cases mh : a = mask
  · subst mh; exact Or.inl (by simpa using c0)
  exact Or.inr ⟨a, (ha.resolve_left zh).resolve_left mh, ⟨zh, mh⟩, rfl⟩
theorem q7c {roots values : List Nat} {nb : Nat}
    (all : ∀ w ∈ roots, q1r1 mask w) (builds : qmf mask roots nb values)
    (hit : qfo mask (values ++ roots) target) (p : qrd mask target) :
    ∃ k t S, k ≤ values.length ∧ t ≤ nb ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots nb with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have ht : qfo mask (ws ++ w :: roots) target :=
      Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    have stepMono {nb' : Nat} (gm : qis mask roots w)
        (tl : qmf mask (w :: roots) nb' ws) (hle : nb' ≤ nb) :
        ∃ k t S, k ≤ (w :: ws).length ∧ t ≤ nb ∧ LiveWord mask target k t S ∧ ∀ u ∈ S, u ∈ roots := by
      have next : ∀ v ∈ w :: roots, q1r1 mask v := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact qta all (Or.inr gm)
        · exact all _ hv
      obtain ⟨k, t, S, hk, ht', live, sub⟩ := ih next tl ht ((ht.resolve_left p.1).resolve_left p.2)
      have available : ∀ v ∈ S, v ∈ roots ++ [w] := fun v h => by simpa [or_comm] using sub v h
      obtain ⟨k', S', hk', hl, hsub⟩ := qlw live (q69 all gm) available
      exact ⟨k', t, S', by simp only [List.length_cons]; omega, by omega, hl, hsub⟩
    cases nb with
    | zero =>
      exact stepMono builds.1 builds.2 (Nat.le_refl 0)
    | succ nb =>
      rcases builds with ⟨gm, tl⟩ | ⟨gn, tl⟩
      · exact stepMono gm tl (Nat.le_refl _)
      · have next : ∀ v ∈ w :: roots, q1r1 mask v := by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact qta all (Or.inl gn)
          · exact all _ hv
        obtain ⟨k, t, S, hk, ht', live, sub⟩ := ih next tl ht ((ht.resolve_left p.1).resolve_left p.2)
        have available : ∀ v ∈ S, v ∈ roots ++ [w] := fun v h => by simpa [or_comm] using sub v h
        obtain ⟨k', t', S', hk', htn, hl, hsub⟩ := qmw live (q9a gn) available
        exact ⟨k', t', S', by simp only [List.length_cons]; omega, by omega, hl, hsub⟩
theorem qe0 {x w : Nat} {ws : List Nat} :
    x ∈ qsc w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [qsc]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: qsc w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]
theorem q9t {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (qsc w ws).Nodup := by
  induction ws with
  | nil => simp [qsc]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: qsc w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [qe0, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩
theorem qfu (w : Nat) (ws : List Nat) :
    (qsc w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [qe0]
theorem qjc {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]
theorem qad {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    q12n a b op keep % 4 = keep ∧
    q12n a b op keep / 4 % 3 = op ∧
    q12n a b op keep / (4 * 3 * 64) = a ∧
    q12n a b op keep / (4 * 3) % 64 = b := by
  unfold q12n
  omega
def q16g (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w
theorem qxv {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (q16g save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd
theorem qou (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ q16g save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h
theorem q1hf {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (q16g (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [q16g, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [q16g, hw, qjc nd, eq]
theorem qms {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (q16g (decide (b ∈ U)) b (q16g (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := q1hf nd eq
  rw [x] at h
  exact q1hf (qxv nd _ _) h
theorem q1h1 {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb
theorem qsh {mask fuel remNot a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hr : remNot ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : qrd mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    qp3 mask (q12n a a 2 keep) (fuel, remNot, ws, history) =
      some (fuel - 1, remNot - 1, qsc (mask ^^^ x) (q16g (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := qad (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [qp3, ke, op, aa, bb, hx]
  simp [hf, hr, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, q16g]
theorem qnb {mask fuel remNot a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : qrd mask (q1la d x y)) (fresh : q1la d x y ∉ ws) :
    qp3 mask (q12n a b (if d then 1 else 0) keep) (fuel, remNot, ws, history) =
      some (fuel - 1, remNot, qsc (q1la d x y)
        (q16g (keep.testBit 1) y (q16g (keep.testBit 0) x ws)),
        (q1la d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := qad (a := a) hb64 oh hk
  simp only [qp3, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, q16g, q1la, qrd]
def qsl (mask : Nat) (target : Nat)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.2.1.Nodup ∧ ∃ k, k ≤ state.1 ∧ LiveWord mask target k state.2.1 state.2.2.1.toFinset
def q18l (mask : Nat) (state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.2.1.length ∧
    ((a = b ∧ op = 2 ∧ state.2.1 ≠ 0 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    qp3 mask (q12n a b op keep) state = some child
theorem qhl {mask fuel u k : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k u (insert (mask ^^^ x) U)) :
    ∃ child, q18l mask (fuel, u + 1, ws, history) child ∧ qsl mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := q1h1 xm
  have p := qcz tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by unfold keep; cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := q16g save x ws
  let child : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
    (fuel - 1, u, qsc (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, Nat.succ_ne_zero u, keepLt⟩, ?_⟩, ?_⟩
  · have eq := qsh (fuel := fuel) (remNot := u + 1) (history := history) ha (by omega)
      (by omega) (Nat.succ_ne_zero u) keepLt hx p fn
    rw [keepBit] at eq
    simpa [child] using eq
  · refine ⟨q9t (qxv nd save x) (fun h => fn (qou save x ws _ h)),
      k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k u (qsc (mask ^^^ x) rest).toFinset
    rw [qfu, q1hf nd he]
    exact tail
theorem qay {mask fuel remNot k : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : q1la d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k remNot (insert (q1la d x y) U)) :
    ∃ child, q18l mask (fuel, remNot, ws, history) child ∧ qsl mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := q1h1 xm
  have hy : ws.getD b 0 = y := q1h1 ym
  let v := q1la d x y
  have p := qcz tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep; cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := q16g saveY y (q16g saveX x ws)
  let child : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
    (fuel - 1, remNot, qsc v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := qnb (fuel := fuel) (remNot := remNot) (history := history) d hab hb (by omega)
      (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨q9t (qxv (qxv nd saveX x) saveY y)
      (fun h => fn (qou saveX x ws _ (qou saveY y _ _ h))), k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k remNot (qsc v rest).toFinset
    rw [qfu, qms nd xy he]
    exact tail
theorem qk7 {mask : Nat} {target : Nat}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.2.1.length ≤ 64) (h : qsl mask target state) :
    (state.2.1 = 0 ∧ target ∈ state.2.2.1) ∨
      ∃ child, q18l mask state child ∧ qsl mask target child := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨nd, k, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨rt, eq, _⟩ := live
    left
    refine ⟨rt, ?_⟩
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u, U, x, rfl, eq, px, fresh, tail⟩ | ⟨U, x, y, d, eq, px, py, xy, fresh, tail⟩
    · exact qhl nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← q1h1 xm, same, q1h1 ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact qay nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : q1la d y x ∉ insert y (insert x U) := by
        rw [qk1 d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k remNot (insert (q1la d y x) U) := by
        rw [qk1 d y x]; exact tail
      exact qay nd width cap eq' xy.symm (by omega) fresh' tail'
theorem qao (base : List Nat) (token : Nat) : (q10w base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then q10w ws (token >>> 1)
      else w :: q10w ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _
theorem qu6 (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (q10w base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [q10w]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then q10w ws (code >>> 1)
        else w :: q10w ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]
theorem qs7 {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : q13w i j mask)
    (all : ∀ w ∈ S, q13w i j w) : q13w i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [q13w, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [q13w, q1la, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
theorem qbm {i : Nat} (mt : q1r1 mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h
variable {rows : Nat}
def q192 (rows : Nat) : Nat := 2 ^ rows - 1
theorem q1rh (v : BitVec rows) : (~~~v).toNat = q192 rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl
theorem qbk (bank : List (BitVec rows)) (i : Nat) :
    qfo (q192 rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))
def qr6 (m g : Nat) : Nat → Nat → Finset Nat → Prop
  | 0, _, s => g ∈ s
  | n + 1, 0, s => qr6 m g n 0 s ∨
      (∃ a ∈ s, ∃ b ∈ s, ∃ d, qr6 m g n 0 (insert (q1la d a b) s))
  | n + 1, t + 1, s => qr6 m g n (t + 1) s ∨
      (∃ a ∈ s, qr6 m g n t (insert (m ^^^ a) s)) ∨
      (∃ a ∈ s, ∃ b ∈ s, ∃ d, qr6 m g n (t + 1) (insert (q1la d a b) s))
theorem qo2 {m g : Nat} {n t : Nat} {s q : Finset Nat} (sub : s ⊆ q)
    (h : qr6 m g n t s) : qr6 m g n t q := by
  induction n generalizing t s q with
  | zero => exact sub h
  | succ n ih =>
    cases t with
    | zero =>
      rcases h with h | ⟨a, ha, b, hb, d, h⟩
      · exact Or.inl (ih sub h)
      · exact Or.inr ⟨a, sub ha, b, sub hb, d, ih (Finset.insert_subset_insert _ sub) h⟩
    | succ t =>
      rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
      · exact Or.inl (ih sub h)
      · exact Or.inr (Or.inl ⟨a, sub ha, ih (Finset.insert_subset_insert _ sub) h⟩)
      · exact Or.inr (Or.inr ⟨a, sub ha, b, sub hb, d, ih (Finset.insert_subset_insert _ sub) h⟩)
theorem qg3 {m g : Nat} {n t1 t2 : Nat} {s : Finset Nat} (hle : t1 ≤ t2)
    (h : qr6 m g n t1 s) : qr6 m g n t2 s := by
  induction n generalizing t1 t2 s with
  | zero => exact h
  | succ n ih =>
    cases t1 with
    | zero =>
      cases t2 with
      | zero => exact h
      | succ t2 =>
        rcases h with h | ⟨a, ha, b, hb, d, h⟩
        · exact Or.inl (ih (Nat.zero_le _) h)
        · exact Or.inr (Or.inr ⟨a, ha, b, hb, d, ih (Nat.zero_le _) h⟩)
    | succ t1 =>
      cases t2 with
      | zero => omega
      | succ t2 =>
        rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
        · exact Or.inl (ih hle h)
        · exact Or.inr (Or.inl ⟨a, ha, ih (by omega) h⟩)
        · exact Or.inr (Or.inr ⟨a, ha, b, hb, d, ih hle h⟩)
abbrev qsr (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m
def q1o6 (m : Nat) (s : Finset Nat) := s.filter (qsr m)
def qm6 (m : Nat) (s : Finset Nat) := s.image fun w => w &&& m
theorem q1s9 {m a : Nat} {s : Finset Nat} (ha : a ∉ s) :
    (q1o6 m (insert a s)).card = (q1o6 m s).card + (if qsr m a then 1 else 0) := by
  by_cases f : qsr m a <;> simp [q1o6, Finset.filter_insert, f, ha]
theorem q1sg (m a : Nat) (s : Finset Nat) :
    (q1o6 m (insert a s)).card ≤ (q1o6 m s).card + (if qsr m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [q1s9 old]
theorem q1sd (m a : Nat) (s : Finset Nat) :
    qm6 m (insert a s) = insert (a &&& m) (qm6 m s) := Finset.image_insert ..
theorem q1re {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]
theorem q10v (m a b : Nat) (d : Bool) :
    q1la d a b &&& m = q1la d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [q1la, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp
theorem q1sa {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    qsr m (mask ^^^ a) ↔ qsr m a := by
  unfold qsr
  rw [q1re sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]
theorem q1s4 {m a b : Nat} {d : Bool} (ha : qsr m a) (hb : qsr m b) :
    qsr m (q1la d a b) := by
  unfold qsr at *
  rw [q10v]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [q1la, ha, hb]
theorem qw4 {m a b : Nat} {d : Bool} (h : qsr m a ∨ qsr m b) :
    q1la d a b &&& m = 0 ∨ q1la d a b &&& m = m ∨
      q1la d a b &&& m = a &&& m ∨ q1la d a b &&& m = b &&& m := by
  rw [q10v]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := qj9 m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha | ha) | (hb | hb) <;> cases d <;>
    simp [q1la, *, top1, top2, right1, right2]
def qdj (m : Nat) (s : Finset Nat) := insert 0 (insert m (qm6 m s))
theorem qj7 {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat)
    (submask : mask &&& m = m) (properGoal : ¬ qsr m goal) :
    ∃ n, n + (q1o6 m s).card ≤ k ∧ qr6 m (goal &&& m) n t (qdj m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0, ?_, ?_⟩
    · simp only [q1o6, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ qdj m {goal}
      simp [qdj, qm6]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n, cap, built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [q1s9 nn] at cap
    have card := q1sg m a u
    have old : a &&& m ∈ qdj m (insert a u) := by simp [qdj, q1sd]
    by_cases f : qsr m a
    · have ff := (q1sa submask a).mpr f
      simp only [f, ff, ite_true] at cap card
      refine ⟨n, by omega, qg3 (Nat.le_succ t) (qo2 ?_ built)⟩
      intro w hw
      simp only [qdj, q1sd, Finset.mem_insert] at hw ⊢
      rcases hw with rfl | rfl | rfl | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (q1sa submask a).mp f
      simp only [f, nf, ite_false] at cap card
      refine ⟨n + 1, by omega, Or.inr (Or.inl ⟨_, old, qo2 ?_ built⟩)⟩
      intro w hw
      simp only [qdj, q1sd, Finset.mem_insert] at hw ⊢
      rw [q1re submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := q1la d a b
    obtain ⟨n, cap, built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n + (q1o6 m (insert v u)).card ≤ k at cap
    rw [q1s9 nn] at cap
    have ca := q1sg m a (insert b u)
    have cb := q1sg m b u
    by_cases simple : qsr m a ∨ qsr m b
    · have budget : n + (q1o6 m (insert a (insert b u))).card ≤ k + 1 := by
        by_cases fa : qsr m a <;> by_cases fb : qsr m b <;>
          simp only [fa, fb, ite_true, ite_false] at ca cb simple
        all_goals first | have vf : qsr m v := q1s4 fa fb; simp only [vf, ite_true] at cap; omega | omega | tauto
      refine ⟨n, budget, qo2 ?_ built⟩
      intro w hw
      simp only [qdj, q1sd, Finset.mem_insert] at hw ⊢
      rcases hw with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := qw4 (d := d) simple
        tauto
      · tauto
    · have fa : ¬qsr m a := fun h => simple (Or.inl h)
      have fb : ¬qsr m b := fun h => simple (Or.inr h)
      simp only [fa, fb, ite_false] at ca cb
      have ha : a &&& m ∈ qdj m (insert a (insert b u)) := by simp [qdj, q1sd]
      have hb : b &&& m ∈ qdj m (insert a (insert b u)) := by simp [qdj, q1sd]
      have sub : qdj m (insert v u) ⊆ insert (q1la d (a &&& m) (b &&& m))
          (qdj m (insert a (insert b u))) := by
        intro w hw
        simp only [qdj, q1sd, Finset.mem_insert] at hw ⊢
        rw [q10v] at hw
        tauto
      refine ⟨n + 1, by omega, ?_⟩
      cases t with
      | zero => exact Or.inr ⟨a &&& m, ha, b &&& m, hb, d, qo2 sub built⟩
      | succ t => exact Or.inr (Or.inr ⟨a &&& m, ha, b &&& m, hb, d, qo2 sub built⟩)
theorem q8j {mask : Nat} {bank : List Nat} {v : Nat} :
    qq6 mask bank v = true ↔ qfo mask bank v := by
  simp [qq6, qfo, or_assoc]
theorem q7 {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : qb0 mask bank v a b = true) : qis mask bank v := by
  simp only [qb0, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, q8j] at h
  exact ⟨a, b, h.1.1, h.1.2, h.2⟩
theorem q9 {mask : Nat} {bank : List Nat} {v a : Nat}
    (h : qf2 mask bank v a = true) : qom mask bank v := by
  simp only [qf2, Bool.and_eq_true, beq_iff_eq, q8j] at h
  exact ⟨a, h.1, h.2⟩
theorem q4 (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) :
    let r := qdd mask needed recipes bank
    qmf mask bank r.2 r.1 := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change
      (let v := w &&& mask
       let res :=
         if needed.contains v && !qq6 mask bank v then
           if qb0 mask bank v (a &&& mask) (b &&& mask) then
             let r := qdd mask needed recipes (v :: bank)
             (v :: r.1, r.2)
           else if qf2 mask bank v (a &&& mask) then
             let r := qdd mask needed recipes (v :: bank)
             (v :: r.1, r.2 + 1)
           else qdd mask needed recipes bank
         else qdd mask needed recipes bank
       qmf mask bank res.2 res.1)
    dsimp only
    split
    · split
      · rename_i _ hm
        have htl := ih ((w &&& mask) :: bank)
        have hgm := q7 hm
        dsimp only at htl ⊢
        cases hr : (qdd mask needed recipes ((w &&& mask) :: bank)).2 with
        | zero => rw [hr] at htl; exact ⟨hgm, htl⟩
        | succ n => rw [hr] at htl; exact Or.inl ⟨hgm, htl⟩
      · split
        · rename_i _ _ hn
          exact Or.inr ⟨q9 hn, ih ((w &&& mask) :: bank)⟩
        · exact ih bank
    · exact ih bank
theorem qi5 (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    qxn mask words = (q1o6 mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : q1cp mask w = true ↔ qsr mask w := by
      simp [q1cp, qsr]
    change (if q1cp mask w then qxn mask ws + 1 else qxn mask ws) = _
    rw [List.toFinset_cons, q1s9 fresh, ih nd.2]
    by_cases h : qsr mask w
    · simp [h, bool.mpr h]
    · have no : q1cp mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]
theorem qi8 {mask nb1 nb2 : Nat} {roots first second : List Nat}
    (left : qmf mask roots nb1 first)
    (right : qmf mask (first ++ roots) nb2 second) :
    qmf mask roots (nb1 + nb2) (first ++ second) := by
  have permWeak {nb : Nat} {bank other vals : List Nat} (perm : bank.Perm other)
      (h : qmf mask bank nb vals) : qmf mask other nb vals :=
    qhh (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h
  induction first generalizing roots nb1 with
  | nil => exact qah (Nat.le_add_left nb2 nb1) right
  | cons w ws ih =>
    have right' : qmf mask (ws ++ w :: roots) nb2 second :=
      permWeak (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right
    cases nb1 with
    | zero =>
      have tl := ih left.2 right'
      cases nb2 with
      | zero => exact ⟨left.1, tl⟩
      | succ nb2 => exact Or.inl ⟨left.1, tl⟩
    | succ nb1 =>
      rw [Nat.succ_add]
      rcases left with ⟨gm, ltl⟩ | ⟨gn, ltl⟩
      · exact Or.inl ⟨gm, by simpa [Nat.succ_add] using ih ltl right'⟩
      · exact Or.inr ⟨gn, ih ltl right'⟩
theorem qa4 {mask goal n t : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : qr6 mask goal n t pool) (supply : ∀ w ∈ pool, qfo mask bank w) :
    ∃ values, values.length ≤ n ∧ qmf mask bank t values ∧
      qfo mask (values ++ bank) goal := by
  induction n generalizing t pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have addMono {w : Nat} (g : qis mask bank w)
        (tail : qr6 mask goal n t (insert w pool)) :
        ∃ values, values.length ≤ n + 1 ∧ qmf mask bank t values ∧
          qfo mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, qfo mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact q9l (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih tail growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · cases t with
        | zero => exact ⟨g, build⟩
        | succ t => exact Or.inl ⟨g, build⟩
      · rcases hit with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    cases t with
    | zero =>
      rcases h with h | ⟨a, ha, b, hb, d, h⟩
      · obtain ⟨values, cap, build, hit⟩ := ih h supply
        exact ⟨values, by omega, build, hit⟩
      · exact addMono ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [q1la]⟩ h
    | succ t =>
      rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
      · obtain ⟨values, cap, build, hit⟩ := ih h supply
        exact ⟨values, by omega, build, hit⟩
      · have growing : ∀ v ∈ insert (mask ^^^ a) pool, qfo mask ((mask ^^^ a) :: bank) v := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact Or.inr (Or.inr List.mem_cons_self)
          · exact q9l (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
        obtain ⟨values, budget, build, hit⟩ := ih h growing
        refine ⟨(mask ^^^ a) :: values, by simp only [List.length_cons]; omega,
          Or.inr ⟨⟨a, supply a ha, rfl⟩, build⟩, ?_⟩
        rcases hit with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
      · exact addMono ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [q1la]⟩ h
theorem q1a {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {bound : (Nat × Nat × List Nat × Nat × Nat)}
    (known : q1rn bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1)
    (submask : mask &&& bound.2.1 = bound.2.1)
    (viable : qsl mask target state) :
    qjf target state bound = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨boundNb, cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k remNot ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let r := qdd cut (qln cut stock ws history) history.reverse stock
  change (decide (remNot ≤ boundNb) && (target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - qxn cut ws < minimum then
      if (qnh cut stock ws).length + (fuel - qxn cut ws) < minimum then
        if (qln cut stock ws history).length + (fuel - qxn cut ws) < minimum then
          decide (r.2 + remNot ≤ boundNb) &&
            decide (r.1.length + (fuel - qxn cut ws) < minimum) &&
            ws.all (fun w => qq6 cut (r.1 ++ stock) (w &&& cut))
        else false
      else false
    else false)) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨_, goalEq⟩, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq] at scan
  obtain ⟨⟨notFit, length⟩, sources⟩ := scan
  have pn : ¬qsr cut target := by simpa [qsr, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := qj7 live cut submask pn
  rw [← qi5 cut nd] at hn
  change n + qxn cut ws ≤ k at hn
  have supply : ∀ w ∈ qdj cut ws.toFinset, qfo cut (r.1 ++ stock) w := by
    intro w hw
    simp only [qdj, qm6, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact q8j.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := qa4 build supply
  have rBuilt : qmf cut stock r.2 r.1 := q4 cut _ history.reverse stock
  have both := qah notFit (qi8 rBuilt built)
  have hit : qfo cut ((r.1 ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact q9l (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (r.1 ++ ys) both hit
  simp only [List.length_append] at enough
  omega
theorem q1h {bounds : List (Nat × Nat × List Nat × Nat × Nat)}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (known : q1rq bounds) (submask : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (viable : qsl mask target state) :
    qlt target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (qjf target state bound || qlt target bounds state) = false
    rw [q1a (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))
def qn6 (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem qv2 (f : (Fin rows → Bool)) (i : Fin rows) :
    (qn6 f).getLsbD i.val = f i := by
  simp only [qn6, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]
theorem qzv (a b : (Fin rows → Bool)) :
    qn6 (fun i => a i && b i) = qn6 a &&& qn6 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, qv2 a ⟨i, hi⟩, qv2 b ⟨i, hi⟩, qv2 _ ⟨i, hi⟩]
theorem q16x (a b : (Fin rows → Bool)) :
    qn6 (fun i => a i || b i) = qn6 a ||| qn6 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, qv2 a ⟨i, hi⟩, qv2 b ⟨i, hi⟩, qv2 _ ⟨i, hi⟩]
def qyw (f : (Fin rows → Bool)) : Nat := (qn6 f).toNat
def q1gq (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  qyw fun i => word.testBit (sourceIndex i).val
theorem qwr : qyw (fun _ : Fin rows => false) = 0 := by
  have eq : qn6 (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [qv2 _ ⟨i, hi⟩]
    simp
  simp [qyw, eq]
theorem qoj (sourceIndex : Fin rows → Fin rows) : q1gq sourceIndex 0 = 0 := by
  simpa [q1gq] using (qwr (rows := rows))
theorem qrj (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q1gq sourceIndex (a &&& b) = q1gq sourceIndex a &&& q1gq sourceIndex b := by
  simp only [q1gq, Nat.testBit_and, qyw, qzv, BitVec.toNat_and]
theorem qx7 (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q1gq sourceIndex (a ||| b) = q1gq sourceIndex a ||| q1gq sourceIndex b := by
  simp only [q1gq, Nat.testBit_or, qyw, q16x, BitVec.toNat_or]
theorem qpg (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q1gq sourceIndex (a ^^^ b) = q1gq sourceIndex a ^^^ q1gq sourceIndex b := by
  have eq : qn6 (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      qn6 (fun i => a.testBit (sourceIndex i).val) ^^^
      qn6 (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, qv2 _ ⟨i, hi⟩, qv2 _ ⟨i, hi⟩, qv2 _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [q1gq, qyw, BitVec.toNat_xor] using congrArg BitVec.toNat eq
theorem q5 (sourceIndex : Fin rows → Fin rows)
    {nb oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : q1rn nb oldMask bank src minimum)
    (masks : q1gq sourceIndex newMask = oldMask)
    (goal : q1gq sourceIndex dst = src)
    (supply : ∀ w ∈ roots, qfo oldMask bank (q1gq sourceIndex w)) :
    q1rn nb newMask roots dst minimum := by
  apply qy1 (q1gq sourceIndex) (qoj sourceIndex) masks
    (fun w => by rw [qpg, masks]) (qrj sourceIndex) (qx7 sourceIndex) supply
  rwa [goal]
theorem qqj (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (q1gq sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  qv2 _ i
theorem qb5 (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (q1gq sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (qn6 _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)
theorem qpy (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : q1r1 (q192 rows) a) (bb : q1r1 (q192 rows) b)
    (eq : q1gq sourceIndex a = q1gq sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [qqj, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, q192, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]
theorem q1j2 (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, goal.testBit e = true → goal.testBit i = false →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, goal.testBit e = true → goal.testBit i = false → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_eq_left (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_eq_right (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left (h3), ite_eq_left (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right (h3n)]
        exact h3
theorem q1r3 (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q1s2 (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q1sc (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q1se (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
def qnu (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
theorem qst {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : qnu goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := q1la op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (qkl tail).2
    change (insert w U).card + 0 ≤ k + 1 at tailSize
    rw [Finset.card_insert_of_notMem wU] at tailSize
    have paCard := Finset.card_insert_le a (insert b U)
    have pbCard := Finset.card_insert_le b U
    have aU : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
      omega
    have bU : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    obtain ⟨f, hf, hr⟩ := ih tail (by
      change (insert w U).card = k + 1
      rw [Finset.card_insert_of_notMem wU]
      omega)
    have keepA : a ∉ insert w U := by simp [wA.symm, aU]
    have keepB : b ∉ insert w U := by simp [wB.symm, bU]
    have other : ∀ x ∈ insert w U, x ≠ w → x ∈ insert a (insert b U) := by
      intro x hx hn
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp hx).resolve_left hn))
    have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
    have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    cases op
    · exact q1j2 goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => q1r3 a b e i h1 h2 h3) (fun e i h1 h2 h3 => q1s2 a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact q1j2 goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => q1sc a b e i h1 h2 h3) (fun e i h1 h2 h3 => q1se a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)
theorem qjg {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, ueq, _⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    · omega
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., q1r3 a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            q1s2 a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., q1sc a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            q1se a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩
namespace PackedRect
theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]
def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)
theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl
def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)
def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12
theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp
theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]
def full : ℕ := 22300745198530623141535718272648361505980415
theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]
theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q
theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q
theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q
theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]
theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl
theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim
def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)
def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)
theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]
theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp
theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp
def rowM : ℕ := 5445847423328601499764522166702896582657
theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩
def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM
def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095
def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)
def hull (p : ℕ) : ℕ := hullC (Nat.land p full)
theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩
theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩
theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩
theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩
def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))
def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))
def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))
def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0
def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orL l)
def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)
def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')
def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)
theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1
theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1
theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1
theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2
theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab
theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2
theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3
theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl
theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)
def avOK1Cov (as : List ℕ) : Bool :=
  Nat.beq (Nat.land (orL as) full) full && avOK1 as
theorem orL_tb (q : ℕ) : ∀ as : List ℕ, (orL as).testBit q = true ↔ ∃ a ∈ as, a.testBit q = true
  | [] => by simp [orL]
  | a :: l => by
    simp only [orL, tb_lor, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, orL_tb q l]
theorem avOK1Cov_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1Cov (zs.map Prod.snd) = true := by
  unfold avOK1Cov
  rw [Bool.and_eq_true]
  refine ⟨?_, avOK1_sound hP⟩
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, full_tb]
  by_cases hq : q < 144
  · obtain ⟨z, hz, hzq⟩ := hP.cov q hq
    have h1 : (orL (zs.map Prod.snd)).testBit q = true :=
      (orL_tb q _).mpr ⟨z.2, List.mem_map_of_mem hz, hP.sub z hz q hzq⟩
    simp [hq, h1]
  · simp [hq]
end PackedRect
def qn3 (w : (Nat × Nat × Nat)) : Nat := w.1
def qq9 (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w, p, n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)
def qbv (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w, p, n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p && !w.testBit n) &&
    stock.all (fun x => x == w || !x.testBit p || x.testBit n)
theorem q2g {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : qq9 mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    qn3 entry ∈ S := by
  obtain ⟨w, p, n⟩ := entry
  simp only [qq9, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp, mn⟩, tp⟩, tn⟩, unequal⟩, rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, q13w p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [qn3, e] using hx)
    simpa [hw, q13w] using h
  have agree := qs7 live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [q13w, tp, falseBit] at agree
theorem q2 {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k : Nat}
    (ok : qbv mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k 0 S) :
    qn3 entry ∈ S := by
  obtain ⟨w, p, n⟩ := entry
  simp only [qbv, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨_, _⟩, tp⟩, tn⟩, _⟩, rest⟩ := ok
  have falseBit : target.testBit n = false := by simpa using tn
  obtain ⟨u, hu, up, un⟩ := qjg live tp falseBit
  have h := List.all_eq_true.mp rest u (sub u hu)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', up, un] at h
  rcases h with (rfl | h) | h
  · exact hu
  · simp at h
  · simp at h
theorem q3 {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k : Nat}
    (ok : witnesses.all (qbv mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k 0 S) :
    (witnesses.map qn3).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact q2 (List.all_eq_true.mp ok entry mem) sub live
theorem q8 {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum : Nat}
    (proper : qrd mask target)
    (masked : ∀ w ∈ stock, q1r1 mask w)
    (ok : witnesses.all (qbv mask target stock) = true)
    (bound : minimum ≤ (witnesses.map qn3).toFinset.card - 1) :
    q1rn 0 mask stock target minimum := by
  intro values build hit
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q7c masked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  have card := Finset.card_le_card (q3 ok sub live)
  have size := (qkl live).2
  omega
theorem q1m {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum cut prior : Nat}
    (proper : qrd mask target)
    (masked : ∀ w ∈ stock, q1r1 mask w)
    (ok : witnesses.all (qbv mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : qrd cut (target &&& cut))
    (supplies : ∀ w ∈ stock, qfo cut cutStock (w &&& cut))
    (known : q1rn 0 cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (q1o6 cut (witnesses.map qn3).toFinset).card) :
    q1rn 0 mask stock target minimum := by
  intro values build hit
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q7c masked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  have subW := q3 ok sub live
  have subFlat : q1o6 cut (witnesses.map qn3).toFinset ⊆ q1o6 cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬qsr cut target := by simpa [qsr, qrd] using cutProper
  obtain ⟨n, budget, built⟩ := qj7 live cut submask pf
  have starts : ∀ w ∈ qdj cut S, qfo cut cutStock w := by
    intro w hw
    simp only [qdj, qm6, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys, len, built', out⟩ := qa4 built starts
  have lower := known ys built' out
  omega
def qam (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes
def q1mv (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ q1gq select mask = mask ∧ q1gq select goal = goal
def q1ij (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right
def q10b (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true
theorem qfe : q10b (fun _ => 0) := by
  simp [q10b]
theorem qo3 {f g : Nat → Nat} (hf : q10b f) (hg : q10b g) :
    q10b (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩
theorem qfx (mask n : Nat) : q10b (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩
theorem qdf (mask n : Nat) : q10b (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩
theorem qhz (move : (List (Nat × Nat) × List (Nat × Nat))) : q10b (q1ij move) := by
  obtain ⟨left, right⟩ := move
  unfold q1ij
  apply qo3
  · induction left with
    | nil => exact qfe
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact qo3 (qfx part count) ih
  · induction right with
    | nil => exact qfe
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact qo3 (qdf part count) ih
def q1q6 (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (q1ij step w)) move) w
theorem qnq : q10b id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]
theorem qfj {f g : Nat → Nat} (hf : q10b f) (hg : q10b g) :
    q10b (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩
theorem qgb (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : q10b (q1q6 move) := by
  induction move with
  | nil => exact qnq
  | cons op ops ih =>
    change q10b (fun w => q1q6 ops (q1ij op w))
    exact qfj ih (qhz op)
theorem qgd (select : Fin rows → Fin rows) : q10b (q1gq select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (q1gq select w).testBit ii.val = true ↔ _
    rw [qqj]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (q1gq select (2 ^ (select ii).val)).testBit ii.val = true
      rw [qqj, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (q1gq select (2^j)).testBit ii.val = true at bit
      rw [qqj, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [qb5 _ _ _ (Nat.le_of_not_gt inside)]
    simp [qb5 _ _ _ (Nat.le_of_not_gt inside)]
theorem q25 {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : q1r1 (q192 rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      q1q6 move (2 ^ i.val) = q1gq select (2 ^ i.val))
    {w : Nat} (masked : q1r1 mask w) : q1q6 move w = q1gq select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [qgb, qgd]
  have source {j : Nat} (bit : w.testBit j = true) :
      q1q6 move (2^j) = q1gq select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, q192, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩
theorem ql7 {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      q1gq select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (q1gq select (2 ^ j.val)).testBit pos.val = _
    rw [qqj, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [qb5 _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]
theorem q8g {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : q1r1 (q192 rows) mask)
    (gm : q1r1 mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      q1q6 move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : q1q6 move mask = mask) (sameGoal : q1q6 move goal = goal) :
    q1mv mask goal select ∧ ∀ w, q1r1 mask w → q1q6 move w = q1gq select w := by
  have agree {w : Nat} (hw : q1r1 mask w) : q1q6 move w = q1gq select w :=
    q25 bm (fun i h => (basis i h).trans (ql7 left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [q1r1])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩
theorem qmh {mask w : Nat} (bm : q1r1 (q192 rows) mask)
    (bw : q1r1 mask w) : q1r1 (q192 rows) w := by
  unfold q1r1 at *
  rw [← bw, Nat.land_assoc, bm, bw]
theorem qai {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : q1mv mask goal select) (maskBounds : q1r1 (q192 rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, q1r1 mask w) :
    LiveWord mask goal k t (S.image (q1gq select)) := by
  let f := q1gq select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : q1r1 mask a) (mb : q1r1 mask b) :
      f a = f b → a = b :=
    qpy select auto.1 (qmh maskBounds ma) (qmh maskBounds mb)
  have proper {a : Nat} (ma : q1r1 mask a) (ha : qrd mask a) :
      qrd mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [q1r1]) (eq.trans (qoj select).symm)),
      fun eq => ha.2 (inj ma (by simp [q1r1]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : q1r1 mask v)
      (ms : ∀ w ∈ S, q1r1 mask w) : f v ∉ S.image f := by
    intro hw
    obtain ⟨w,hs,eq⟩ := Finset.mem_image.mp hw
    exact hv (inj (ms w hs) mv eq ▸ hs)
  induction live using LiveWord.ind with
  | stop hp =>
    rw [Finset.image_singleton, auto.2.2]
    exact LiveWord.stop hp
  | @unary k t U a ha fresh tail ih =>
    let v := mask ^^^ a
    have ma := masked a (Finset.mem_insert_self ..)
    have mv : q1r1 mask v := by
      apply qta (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, q1r1 mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change q1gq select (mask ^^^ a) = _
      rw [qpg, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := q1la op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : q1r1 mask v := by
      apply qta (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, q1la]⟩
    have hnew : ∀ w ∈ insert v U, q1r1 mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = q1la op (f a) (f b) := by
      cases op
      · exact qrj ..
      · exact qx7 ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht
def ql5 (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => qsc (q1q6 m w) next) ws
theorem qp6 {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, q1q6 m w = q1gq select w) :
    (ql5 m ws).toFinset = ws.toFinset.image (q1gq select) := by
  induction ws with
  | nil => simp [ql5]
  | cons w ws ih =>
    change (qsc (q1q6 m w) (ql5 m ws)).toFinset = _
    rw [qfu, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]
def q1ej (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0
def qvw (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows
theorem qic (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (qvw w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (qvw w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]
def q110 (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := qvw w chart.val
def q1pf (mask goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, mask.testBit (q1ej chart i.val) = true ∧ goal.testBit (q1ej chart i.val) = true) ∧
  (∀ i : Fin 12, mask.testBit (q1ej chart (12 + i.val)) = true ∧ goal.testBit (q1ej chart (12 + i.val)) = false)
def qrq (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (q1pf mask goal c) (by unfold q1pf; infer_instance)
theorem qio {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : qrq mask goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    q1pf mask goal c := by
  subst chart
  unfold q1pf
  exact of_decide_eq_true ok
theorem qj3 (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (q110 chart w).testBit i = w.testBit (q1ej chart i) := by
  exact qic w chart.val i (by rw [chart.property]; exact hi)
theorem qir {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q1pf mask goal chart) {i : Nat} (hi : i < 12) :
    mask.testBit (q1ej chart i) = true := (ok.1 ⟨i, hi⟩).1
theorem q17f {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q1pf mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (q1ej chart i) = true := (ok.1 ⟨i, hi⟩).2
theorem qlr {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q1pf mask goal chart) {i : Nat} (hi : i < 12) :
    mask.testBit (q1ej chart (12 + i)) = true := (ok.2 ⟨i, hi⟩).1
theorem q15p {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q1pf mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (q1ej chart (12 + i)) = false := (ok.2 ⟨i, hi⟩).2
theorem q95 {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : q1pf mask goal chart) (nd : ws.Nodup) (kw : qnu goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (q110 chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (q1ej chart p) (q1ej chart (12 + n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q / 12) (q % 12) = w),
    PackedRect.rectW (q110 chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) : (12 * a + b) / 12 = a ∧ (12 * a + b) % 12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega, ?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (q17f ok hp) (q17f ok hp') (q15p ok hn)
        (q15p ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (q17f ok (show q / 12 < 12 by omega))
        (q15p ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp member, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (q17f ok hp) (q15p ok hn)).2
      change (label (q / 12) (q % 12)).testBit (q1ej chart (q / 12)) = true ∧
        (label (q / 12) (q % 12)).testBit (q1ej chart (12 + q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (q110 chart w) (q / 12) (q % 12) hp hn
        ((qj3 chart w (by omega)).trans h.1)
        ((qj3 chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw
theorem qqv {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : q1pf mask goal chart) (tight : ws.length = fuel + 1)
    (viable : qsl mask goal (fuel, 0, ws, [])) : PackedRect.rectOK1 (ws.map (q110 chart)) = true := by
  obtain ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qkl live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + 0 ≤ k + 1 at card
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  exact q95 ok nd (qst live hk)
def qrn (mask : Nat) (sign : Nat → Bool) (w : Nat) : Nat :=
  if sign w then mask ^^^ w else w
def q1y (mask goal : Nat) (ws : Finset Nat) (sign : Nat → Bool) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, mask.testBit e = true → goal.testBit e = true →
      mask.testBit i = true → goal.testBit i = false →
      f e i ∈ ws ∧ (qrn mask sign (f e i)).testBit e = true ∧
        (qrn mask sign (f e i)).testBit i = false) ∧
    (∀ e i e' i', mask.testBit e = true → goal.testBit e = true →
      mask.testBit e' = true → goal.testBit e' = true →
      mask.testBit i = true → goal.testBit i = false →
      mask.testBit i' = true → goal.testBit i' = false →
      f e i = f e' i' → f e i' = f e i)
theorem qcg (mask goal : Nat) (D D' : Finset Nat) (sign sign' : Nat → Bool)
    (u v w : Nat) (c : Nat → Nat → Bool) (f : Nat → Nat → Nat)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D ∧ sign x = sign' x)
    (hf : ∀ e i, mask.testBit e = true → goal.testBit e = true →
      mask.testBit i = true → goal.testBit i = false →
      f e i ∈ D' ∧ (qrn mask sign' (f e i)).testBit e = true ∧
        (qrn mask sign' (f e i)).testBit i = false)
    (hr : ∀ e i e' i', mask.testBit e = true → goal.testBit e = true →
      mask.testBit e' = true → goal.testBit e' = true →
      mask.testBit i = true → goal.testBit i = false →
      mask.testBit i' = true → goal.testBit i' = false →
      f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, mask.testBit e = true → mask.testBit i = true →
      (qrn mask sign' w).testBit e = true → (qrn mask sign' w).testBit i = false →
      c e i = true → (qrn mask sign u).testBit e = true ∧ (qrn mask sign u).testBit i = false)
    (hcv : ∀ e i, mask.testBit e = true → mask.testBit i = true →
      (qrn mask sign' w).testBit e = true → (qrn mask sign' w).testBit i = false →
      c e i = false → (qrn mask sign v).testBit e = true ∧ (qrn mask sign v).testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    q1y mask goal D sign := by
  have hg : ∀ e i, f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i h
    rw [ite_eq_left h]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i hme he hmi hi
    dsimp only
    obtain ⟨h1, h2, h3⟩ := hf e i hme he hmi hi
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i hme hmi h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i hme hmi h2 h3 hcc⟩
    · rw [ite_eq_right hw]
      obtain ⟨hmem, hsg⟩ := hsub _ h1 hw
      exact ⟨hmem, by simpa [qrn, hsg] using h2, by simpa [qrn, hsg] using h3⟩
  · intro e i e' i' hme he hme' he' hmi hi hmi' hi' heq
    dsimp only at heq ⊢
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
        (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' hme he hme' he' hmi hi hmi' hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left h3, ite_eq_left h1, hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right h2] at heq'
        have hm := (hf e' i' hme' he' hmi' hi').1
        rcases hg e i h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right h1] at heq'
        have hm := (hf e i hme he hmi hi).1
        rcases hg e' i' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' hme he hme' he' hmi hi hmi' hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right h3n]
        exact h3
theorem q1ok (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a &&& b)).testBit e = true) (h2 : (mask ^^^ (a &&& b)).testBit i = false)
    (h3 : (mask ^^^ a).testBit e = true) :
    (mask ^^^ a).testBit e = true ∧ (mask ^^^ a).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_and, hme, hmi] at h1 h2 h3 ⊢
  cases hai : a.testBit i <;> cases hbi : b.testBit i <;> simp_all
theorem q1o1 (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a &&& b)).testBit e = true) (h2 : (mask ^^^ (a &&& b)).testBit i = false)
    (h3 : (mask ^^^ a).testBit e = false) :
    (mask ^^^ b).testBit e = true ∧ (mask ^^^ b).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_and, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> cases hbi : b.testBit i <;> simp_all
theorem q1s1 (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a ||| b)).testBit e = true) (h2 : (mask ^^^ (a ||| b)).testBit i = false)
    (h3 : (!(mask ^^^ a).testBit i) = true) :
    (mask ^^^ a).testBit e = true ∧ (mask ^^^ a).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_or, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> simp_all
theorem q1qx (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a ||| b)).testBit e = true) (h2 : (mask ^^^ (a ||| b)).testBit i = false)
    (h3 : (!(mask ^^^ a).testBit i) = false) :
    (mask ^^^ b).testBit e = true ∧ (mask ^^^ b).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_or, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> cases hbi : b.testBit i <;> simp_all
theorem q6o {mask goal : Nat} {k t : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) (tight : S.card + t = k + 1) :
    ∃ sign : Nat → Bool, q1y mask goal S sign := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl, _⟩ := live
    refine ⟨fun _ => false, fun _ _ => goal, ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
    intro e i _ he _ hi
    exact ⟨by simp, by simpa [qrn] using he, by simpa [qrn] using hi⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, rfl, rfl, pa, fresh, tail⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · let v := mask ^^^ a
      have vU : v ∉ U := fun h => fresh (Finset.mem_insert_of_mem h)
      have vA : v ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have tailSize := (qkl tail).2
      change (insert v U).card + u ≤ k + 1 at tailSize
      rw [Finset.card_insert_of_notMem vU] at tailSize
      have paCard := Finset.card_insert_le a U
      have aU : a ∉ U := by
        intro h
        rw [Finset.insert_eq_of_mem h] at tight
        omega
      rw [Finset.card_insert_of_notMem aU] at tight
      obtain ⟨sign', f', hf', hr'⟩ := ih tail (by
        change (insert v U).card + u = k + 1
        rw [Finset.card_insert_of_notMem vU]
        omega)
      let sign : Nat → Bool := fun x => if x = a then !sign' v else sign' x
      have aNotIn : a ∉ insert v U := by simp [vA.symm, aU]
      have flipBit (r : Nat) (mr : mask.testBit r = true) :
          (qrn mask sign a).testBit r = (qrn mask sign' v).testBit r := by
        simp only [qrn, sign, ite_true, v]
        cases sign' v <;> simp [Nat.testBit_xor, mr]
      refine ⟨sign, fun e i => if f' e i = v then a else f' e i, ?_, ?_⟩
      · intro e i hme he hmi hi
        dsimp only
        obtain ⟨h1, h2, h3⟩ := hf' e i hme he hmi hi
        by_cases hv : f' e i = v
        · rw [hv] at h2 h3
          rw [ite_eq_left hv]
          exact ⟨Finset.mem_insert_self .., by rwa [flipBit e hme], by rwa [flipBit i hmi]⟩
        · rw [ite_eq_right hv]
          have hmem : f' e i ∈ U := (Finset.mem_insert.mp h1).resolve_left hv
          have hne : f' e i ≠ a := fun eq => aU (eq ▸ hmem)
          exact ⟨Finset.mem_insert_of_mem hmem,
            by simpa [qrn, sign, hne] using h2,
            by simpa [qrn, sign, hne] using h3⟩
      · intro e i e' i' hme he hme' he' hmi hi hmi' hi' heq
        dsimp only at heq ⊢
        have hInj : ∀ x ∈ insert v U, ∀ y ∈ insert v U,
            (if x = v then a else x) = (if y = v then a else y) → x = y := by
          intro x hx y hy hxy
          by_cases hxv : x = v <;> by_cases hyv : y = v
          · exact hxv.trans hyv.symm
          · rw [ite_eq_left hxv, ite_eq_right hyv] at hxy
            exact absurd (hxy ▸ hy) aNotIn
          · rw [ite_eq_right hxv, ite_eq_left hyv] at hxy
            exact absurd (hxy.symm ▸ hx) aNotIn
          · simpa [hxv, hyv] using hxy
        have eqf := hInj _ (hf' e i hme he hmi hi).1 _ (hf' e' i' hme' he' hmi' hi').1 heq
        have hstep := hr' e i e' i' hme he hme' he' hmi hi hmi' hi' eqf
        rw [hstep]
    · let v := q1la op a b
      have vU : v ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      have vA : v ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have vB : v ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
      have tailSize := (qkl tail).2
      change (insert v U).card + t ≤ k + 1 at tailSize
      rw [Finset.card_insert_of_notMem vU] at tailSize
      have paCard := Finset.card_insert_le a (insert b U)
      have pbCard := Finset.card_insert_le b U
      have aU : a ∉ U := by
        intro h
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
        omega
      have bU : b ∉ U := by
        intro h
        rw [Finset.insert_eq_of_mem h] at tight
        have := Finset.card_insert_le a U
        omega
      have aNotIn : a ∉ insert v U := by simp [vA.symm, aU]
      have bNotIn : b ∉ insert v U := by simp [vB.symm, bU]
      obtain ⟨sign', f', hf', hr'⟩ := ih tail (by
        change (insert v U).card + t = k + 1
        rw [Finset.card_insert_of_notMem vU]
        omega)
      let s := sign' v
      let sign : Nat → Bool := fun x => if x = a ∨ x = b then s else sign' x
      have hsub : ∀ x ∈ insert v U, x ≠ v → x ∈ insert a (insert b U) ∧ sign x = sign' x := by
        intro x hx hnv
        have hxU : x ∈ U := (Finset.mem_insert.mp hx).resolve_left hnv
        have hxa : x ≠ a := fun eq => aU (eq ▸ hxU)
        have hxb : x ≠ b := fun eq => bU (eq ▸ hxU)
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxU), by simp [sign, hxa, hxb]⟩
      have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
      have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
      have hsa : sign a = s := by simp [sign]
      have hsb : sign b = s := by simp [sign]
      refine ⟨sign, ?_⟩
      cases hs : s with
      | false =>
        have hwa : qrn mask sign a = a := by simp [qrn, hsa, hs]
        have hwb : qrn mask sign b = b := by simp [qrn, hsb, hs]
        have hwv : qrn mask sign' v = q1la op a b := by simp [qrn, s, hs, v]
        cases op
        · exact qcg mask goal _ _ sign sign' a b v (fun _ i => !(a.testBit i)) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i _ _ h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q1r3 a b e i h1 h2 h3)
            (fun e i _ _ h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q1s2 a b e i h1 h2 h3)
            (fun _ _ _ _ h => h.symm)
        · exact qcg mask goal _ _ sign sign' a b v (fun e _ => a.testBit e) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i _ _ h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q1sc a b e i h1 h2 h3)
            (fun e i _ _ h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q1se a b e i h1 h2 h3)
            (fun _ _ _ _ _ => rfl)
      | true =>
        have hwa : qrn mask sign a = mask ^^^ a := by simp [qrn, hsa, hs]
        have hwb : qrn mask sign b = mask ^^^ b := by simp [qrn, hsb, hs]
        have hwv : qrn mask sign' v = mask ^^^ q1la op a b := by simp [qrn, s, hs, v]
        cases op
        · exact qcg mask goal _ _ sign sign' a b v (fun e _ => (mask ^^^ a).testBit e) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q1ok mask a b e i hme hmi h1 h2 h3)
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q1o1 mask a b e i hme hmi h1 h2 h3)
            (fun _ _ _ _ _ => rfl)
        · exact qcg mask goal _ _ sign sign' a b v (fun _ i => !((mask ^^^ a).testBit i)) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q1s1 mask a b e i hme hmi h1 h2 h3)
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q1qx mask a b e i hme hmi h1 h2 h3)
            (fun _ _ _ _ h => h.symm)
theorem q1 {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    {ws : List Nat} {sign : Nat → Bool}
    (ok : q1pf mask goal chart) (nd : ws.Nodup) (kw : q1y mask goal ws.toFinset sign) :
    PackedRect.avOK1Cov (ws.map (fun w => PackedRect.rectW (q110 chart (qrn mask sign w)))) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (q1ej chart p) (q1ej chart (12 + n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q / 12) (q % 12) = w),
    PackedRect.rectW (q110 chart (qrn mask sign w)))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) : (12 * a + b) / 12 = a ∧ (12 * a + b) % 12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega, ?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (qir ok hp) (q17f ok hp) (qir ok hp') (q17f ok hp')
        (qlr ok hn) (q15p ok hn) (qlr ok hn') (q15p ok hn')
        (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt q (by decide)
      have member := (good _ _ (qir ok hp) (q17f ok hp) (qlr ok hn) (q15p ok hn)).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp member, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (qir ok hp) (q17f ok hp) (qlr ok hn) (q15p ok hn)).2
      change (qrn mask sign (label (q / 12) (q % 12))).testBit (q1ej chart (q / 12)) = true ∧
        (qrn mask sign (label (q / 12) (q % 12))).testBit (q1ej chart (12 + q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (q110 chart (qrn mask sign w)) (q / 12) (q % 12) hp hn
        ((qj3 chart _ (by omega)).trans h.1)
        ((qj3 chart _ (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1Cov_sound partition
  simpa only [List.map_map, Function.comp_def, part] using hw
def qjn {α : Type} (word : Nat) (cont : Nat → α) : α :=
  cont word
theorem qaq {α : Type} (word : Nat) (cont : Nat → α) :
    qjn word cont = cont word := by cases word <;> rfl
def qf8 (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => qjn w (fun v => next (fun rest => k (v :: rest)))) words) cont
theorem q8m (words : List Nat) (cont : List Nat → Bool) :
    qf8 words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change qjn w (fun v => qf8 ws (fun rest => cont (v :: rest))) = _
    rw [qaq, ih]
def q97 (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) : Bool :=
  let (boundNb, mask, stock, lower, goal) := bound
  let (fuel, remNot, ws, history) := state
  (remNot ≤ boundNb) && (target &&& mask) == goal && goal != 0 && goal != mask &&
    qjn (fuel - qxn mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        qf8 (qnh mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            qf8 (qet mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                let r := qdd mask needed history.reverse stock
                qf8 r.1 (fun replay =>
                  decide (r.2 + remNot ≤ boundNb) && decide (replay.length + remaining < lower) &&
                    ws.all (fun w => qq6 mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)
theorem q15 (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) :
    q97 target state bound = qjf target state bound := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨boundNb, mask, stock, lower, goal⟩ := bound
  simp [q97, qjf, q8m, qaq, Nat.blt_eq]
def q8d (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => q97 target state bound || later) bounds
theorem q21 (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
    q8d target bounds state = qlt target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (q97 target state bound || q8d target bounds state) =
      (qjf target state bound || qlt target bounds state)
    rw [q15, ih]
def qcx (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (qn3 entry))
def q15m (mask : Nat) (stock : List Nat) (fuel remNot : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (q128 stock fuel remNot token) else none
      else (previous (parent - 1)).bind (qp3 mask token)) (fuel + 1)) i
def q1rl (count : Nat) (states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat))))
    (links : (Nat → Nat → Option (Nat × Nat))) (parent token : Nat)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match links parent token with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 && saved.2.1 == state.2.1 &&
          if auto == 0 then saved.2.2.1 == state.2.2.1
          else match moves[auto - 1]? with
               | none => false
               | some m => saved.2.2.1 == ql5 m state.2.2.1
def qlm (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      qjn (p &&& w) (fun up =>
        qjn (n &&& w) (fun down =>
          rest up down &&
            qjn (p ^^^ up) (fun offP =>
              qjn (if directed then n else n ^^^ down) (rest offP))))) ws
theorem qot {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢
theorem q2x {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : qlm directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    change (Nat.beq positive 0 || Nat.beq negative 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p, hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n, hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      qjn (positive &&& w) (fun up =>
        qjn (negative &&& w) (fun down =>
          qlm directed ws up down &&
            qjn (positive ^^^ up) (fun offP =>
              qjn (if directed then negative else negative ^^^ down)
                (qlm directed ws offP))))) = false at fail
    simp only [qaq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p, n, hp, hn, agree⟩ := ih off
      have hp' := qot hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply qot
          simpa [mode] using hn
        refine ⟨p, n, hp'.1, hn'.1, ?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p, n, hp'.1, hn', ?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail
theorem q73 {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : q1r1 mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    qlm directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : qlm directed ws goal (mask ^^^ goal) = false := by
    cases h : qlm directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, agree⟩ := q2x openPair
  have pm := qbm goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => qbm goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := qs7 live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode, q13w] using agree w (List.mem_toFinset.mp hw))
    simp [q13w, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w, hw, a, b⟩ := qjg live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same
def qqt (ws : List Nat) : Nat → Nat → (Nat × Nat) :=
  List.rec
    (fun p n => if Nat.beq p 0 || Nat.beq n 0 then (0, 0) else (p, n))
    (fun w _ rest p n =>
      if Nat.beq p 0 || Nat.beq n 0 then (0, 0)
      else
        qjn (p &&& w) (fun up =>
          qjn (n &&& w) (fun down =>
            let r1 := rest up down
            qjn (p ^^^ up) (fun offP =>
              let r2 := rest offP n
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))) ws
theorem q8i {ws : List Nat} {positive negative : Nat} :
    (∀ p, (qqt ws positive negative).1.testBit p = true →
      ∃ n, positive.testBit p = true ∧ negative.testBit n = true ∧
        ∀ w ∈ ws, w.testBit p = true → w.testBit n = true) ∧
    (∀ n, (qqt ws positive negative).2.testBit n = true →
      ∃ p, positive.testBit p = true ∧ negative.testBit n = true ∧
        ∀ w ∈ ws, w.testBit p = true → w.testBit n = true) := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    constructor
    · intro p hp
      change (if Nat.beq positive 0 || Nat.beq negative 0 then (0, 0) else (positive, negative)).1.testBit p = true at hp
      by_cases h0 : (Nat.beq positive 0 || Nat.beq negative 0) = true
      · simp [h0] at hp
      · simp only [h0, ite_false] at hp
        simp only [Bool.or_eq_true, Nat.beq_eq, not_or] at h0
        obtain ⟨n, hn⟩ := nonempty h0.2
        exact ⟨n, hp, hn, by simp⟩
    · intro n hn
      change (if Nat.beq positive 0 || Nat.beq negative 0 then (0, 0) else (positive, negative)).2.testBit n = true at hn
      by_cases h0 : (Nat.beq positive 0 || Nat.beq negative 0) = true
      · simp [h0] at hn
      · simp only [h0, ite_false] at hn
        simp only [Bool.or_eq_true, Nat.beq_eq, not_or] at h0
        obtain ⟨p, hp⟩ := nonempty h0.1
        exact ⟨p, hp, hn, by simp⟩
  | cons w ws ih =>
    constructor
    · intro p hp
      change (if Nat.beq positive 0 || Nat.beq negative 0 then (0, 0)
        else qjn (positive &&& w) (fun up =>
          qjn (negative &&& w) (fun down =>
            let r1 := qqt ws up down
            qjn (positive ^^^ up) (fun offP =>
              let r2 := qqt ws offP negative
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))).1.testBit p = true at hp
      cases h0 : (Nat.beq positive 0 || Nat.beq negative 0)
      · simp only [h0, Bool.false_eq_true, ite_false, qaq, Nat.testBit_or, Bool.or_eq_true] at hp
        rcases hp with h1 | h2
        · obtain ⟨n, hp', hn', hall⟩ := (ih (positive := positive &&& w) (negative := negative &&& w)).1 p h1
          rw [Nat.testBit_and, Bool.and_eq_true] at hp' hn'
          refine ⟨n, hp'.1, hn'.1, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro _; exact hn'.2
          · exact hall a tl
        · obtain ⟨n, hp', hn', hall⟩ := (ih (positive := positive ^^^ (positive &&& w)) (negative := negative)).1 p h2
          have hpo := qot hp'
          refine ⟨n, hpo.1, hn', fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro hwp; simp [hpo.2] at hwp
          · exact hall a tl
      · simp [h0] at hp
    · intro n hn
      change (if Nat.beq positive 0 || Nat.beq negative 0 then (0, 0)
        else qjn (positive &&& w) (fun up =>
          qjn (negative &&& w) (fun down =>
            let r1 := qqt ws up down
            qjn (positive ^^^ up) (fun offP =>
              let r2 := qqt ws offP negative
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))).2.testBit n = true at hn
      cases h0 : (Nat.beq positive 0 || Nat.beq negative 0)
      · simp only [h0, Bool.false_eq_true, ite_false, qaq, Nat.testBit_or, Bool.or_eq_true] at hn
        rcases hn with h1 | h2
        · obtain ⟨p, hp', hn', hall⟩ := (ih (positive := positive &&& w) (negative := negative &&& w)).2 n h1
          rw [Nat.testBit_and, Bool.and_eq_true] at hp' hn'
          refine ⟨p, hp'.1, hn'.1, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro _; exact hn'.2
          · exact hall a tl
        · obtain ⟨p, hp', hn', hall⟩ := (ih (positive := positive ^^^ (positive &&& w)) (negative := negative)).2 n h2
          have hpo := qot hp'
          refine ⟨p, hpo.1, hn', fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro hwp; simp [hpo.2] at hwp
          · exact hall a tl
      · simp [h0] at hn
theorem q7k {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 1 S) :
    ∃ h : Nat,
      (∀ i j, (∀ w ∈ S, w.testBit i = true → w.testBit j = true) →
        h.testBit i = true → h.testBit j = true) ∧
      (∀ p n, mask.testBit p = true → goal.testBit p = true →
        mask.testBit n = true → goal.testBit n = false →
        (∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false) ∨
        (h.testBit p = false ∧ h.testBit n = true)) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨h0, _, _⟩ := live
    omega
  | succ k ih =>
    rcases live with ⟨u, U, a, hu, rfl, pa, fresh, tail⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · have hu0 : u = 0 := by omega
      subst hu0
      refine ⟨a, ?_, ?_⟩
      · intro i j hall ha
        exact hall a (Finset.mem_insert_self ..) ha
      · intro p n hmp hp hmn hn
        obtain ⟨w, hw, wp, wn⟩ := qjg tail hp hn
        rcases Finset.mem_insert.mp hw with rfl | hU
        · right
          rw [Nat.testBit_xor, hmp] at wp
          rw [Nat.testBit_xor, hmn] at wn
          constructor
          · cases hap : a.testBit p
            · rfl
            · simp [hap] at wp
          · cases han : a.testBit n
            · simp [han] at wn
            · rfl
        · exact Or.inl ⟨w, Finset.mem_insert_of_mem hU, wp, wn⟩
    · obtain ⟨h, hmono, hsep⟩ := ih tail
      refine ⟨h, ?_, ?_⟩
      · intro i j hall hi
        apply hmono i j _ hi
        intro w hw wi
        rcases Finset.mem_insert.mp hw with rfl | hU
        · have ha := hall a (Finset.mem_insert_self ..)
          have hb := hall b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
          cases op <;> simp only [q1la, Bool.false_eq_true, ite_true, ite_false,
            Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at wi ⊢
          · exact ⟨ha wi.1, hb wi.2⟩
          · exact wi.imp ha hb
        · exact hall w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU)) wi
      · intro p n hmp hp hmn hn
        rcases hsep p n hmp hp hmn hn with ⟨w, hw, wp, wn⟩ | hneg
        · rcases Finset.mem_insert.mp hw with rfl | hU
          · left
            cases op
            · by_cases ha : a.testBit n = false
              · exact ⟨a, Finset.mem_insert_self .., q1r3 a b p n wp wn (by simp [ha])⟩
              · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
                  q1s2 a b p n wp wn (by cases h' : a.testBit n <;> simp_all)⟩
            · by_cases ha : a.testBit p = true
              · exact ⟨a, Finset.mem_insert_self .., q1sc a b p n wp wn ha⟩
              · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
                  q1se a b p n wp wn (by cases h' : a.testBit p <;> simp_all)⟩
          · exact Or.inl ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU), wp, wn⟩
        · exact Or.inr hneg
theorem qfa {mask goal : Nat} {ws : List Nat} {k : Nat}
    (goalMask : q1r1 mask goal) (live : LiveWord mask goal k 1 ws.toFinset) :
    let miss := qqt ws goal (mask ^^^ goal)
    qlm true ws miss.2 miss.1 = true := by
  dsimp only
  by_contra fail
  have openPair : qlm true ws (qqt ws goal (mask ^^^ goal)).2
      (qqt ws goal (mask ^^^ goal)).1 = false := by
    cases h : qlm true ws (qqt ws goal (mask ^^^ goal)).2
        (qqt ws goal (mask ^^^ goal)).1 <;> simp_all
  obtain ⟨n1, p2, hn1, hp2, hfall⟩ := q2x openPair
  obtain ⟨p1, hp1, hmn1, hall1⟩ := (q8i (ws := ws) (positive := goal) (negative := mask ^^^ goal)).2 n1 hn1
  obtain ⟨n2, hp2g, hmn2, hall2⟩ := (q8i (ws := ws) (positive := goal) (negative := mask ^^^ goal)).1 p2 hp2
  have negInfo {x : Nat} (hx : (mask ^^^ goal).testBit x = true) :
      mask.testBit x = true ∧ goal.testBit x = false := by
    rw [Nat.testBit_xor] at hx
    have imp := fun ht : goal.testBit x = true => qbm goalMask ht
    cases hm : mask.testBit x <;> cases ht : goal.testBit x <;> simp_all
  have xn1 := negInfo hmn1
  have xn2 := negInfo hmn2
  obtain ⟨h, hmono, hsep⟩ := q7k live
  have hn1_h : h.testBit n1 = true := by
    rcases hsep p1 n1 (qbm goalMask hp1) hp1 xn1.1 xn1.2 with ⟨w, hw, wp, wn⟩ | ⟨_, h1⟩
    · have := hall1 w (List.mem_toFinset.mp hw) wp; simp [wn] at this
    · exact h1
  have hp2_h : h.testBit p2 = false := by
    rcases hsep p2 n2 (qbm goalMask hp2g) hp2g xn2.1 xn2.2 with ⟨w, hw, wp, wn⟩ | ⟨h0, _⟩
    · have := hall2 w (List.mem_toFinset.mp hw) wp; simp [wn] at this
    · exact h0
  have hcont := hmono n1 p2 (fun w hw => by simpa using hfall w (List.mem_toFinset.mp hw)) hn1_h
  simp [hp2_h] at hcont
def q10j (ws : List Nat) (idx p n seenP seenN : Nat) (acc : Nat × Nat) : Nat × Nat :=
  if Nat.beq p 0 || Nat.beq n 0 then acc
  else match ws with
  | [] => (acc.1 ||| seenP, acc.2 ||| seenN)
  | w :: rest =>
    qjn (p &&& w) fun p1 =>
      qjn (n &&& w) fun n1 =>
        qjn (p ^^^ p1) fun p0 =>
          qjn (n ^^^ n1) fun n0 =>
            let a1 := q10j rest (idx + 1) p1 n1 seenP seenN acc
            let a2 := q10j rest (idx + 1) p0 n0 seenP seenN a1
            if Nat.beq seenP 0 && Nat.beq seenN 0 then
              let bit := 1 <<< idx
              let a3 := q10j rest (idx + 1) p1 n0 bit 0 a2
              q10j rest (idx + 1) p0 n1 0 bit a3
            else a2
def qc (mask : Nat) (c : { rows : List Nat // rows.length = 24 })
    (fpMask fnMask : Nat) : List Nat → Nat → Nat → (List Nat → Bool) → Bool
  | [], _, _, k => k []
  | w :: rest, idx, ambig, k =>
    if fpMask.testBit idx then
      qjn (PackedRect.rectW (q110 c w)) fun rw =>
        qc mask c fpMask fnMask rest (idx + 1) ambig (fun tl => k (rw :: tl))
    else if fnMask.testBit idx then
      qjn (PackedRect.rectW (q110 c (mask ^^^ w))) fun rw =>
        qc mask c fpMask fnMask rest (idx + 1) ambig (fun tl => k (rw :: tl))
    else if ambig == 0 then false
    else
      qjn (PackedRect.rectW (q110 c w)) fun rwP =>
        qjn (PackedRect.rectW (q110 c (mask ^^^ w))) fun rwN =>
          qc mask c fpMask fnMask rest (idx + 1) (ambig - 1) (fun tl => k (rwP :: tl) && k (rwN :: tl))
def qat (mask goal : Nat) (c : { rows : List Nat // rows.length = 24 }) (ws : List Nat) : Bool :=
  let u := q10j ws 0 goal (mask ^^^ goal) 0 0 (0, 0)
  if !Nat.beq (u.1 &&& u.2) 0 then true
  else qc mask c u.1 u.2 ws 0 4 (fun rws => !PackedRect.avOK1Cov rws)
theorem qc1 {mask : Nat} {all : List Nat} {sign : Nat → Bool} {f : Nat → Nat → Nat}
    {ws : List Nat} {idx p n seenP seenN : Nat} {acc : Nat × Nat}
    (hDrop : all.drop idx = ws)
    (hAcc : (∀ j, acc.1.testBit j = true → sign (all.getD j 0) = false) ∧
      (∀ j, acc.2.testBit j = true → sign (all.getD j 0) = true))
    (hAct : ∀ p' n', p.testBit p' = true → n.testBit n' = true →
      (seenP = 0 ∧ seenN = 0 →
        f p' n' ∈ ws ∧ mask.testBit p' = true ∧ mask.testBit n' = true ∧
        (qrn mask sign (f p' n')).testBit p' = true ∧
        (qrn mask sign (f p' n')).testBit n' = false) ∧
      ((seenP ≠ 0 ∨ seenN ≠ 0) →
        (∀ u ∈ ws, u.testBit p' = u.testBit n') →
        (∀ j, seenP.testBit j = true → sign (all.getD j 0) = false) ∧
        (∀ j, seenN.testBit j = true → sign (all.getD j 0) = true))) :
    (∀ j, (q10j ws idx p n seenP seenN acc).1.testBit j = true → sign (all.getD j 0) = false) ∧
    (∀ j, (q10j ws idx p n seenP seenN acc).2.testBit j = true → sign (all.getD j 0) = true) := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! hall
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i; simp [hall i]
  have sepNe {u : Nat} {p' n' : Nat} (hmp : mask.testBit p' = true) (hmn : mask.testBit n' = true)
      (h1 : (qrn mask sign u).testBit p' = true)
      (h2 : (qrn mask sign u).testBit n' = false)
      (heq : u.testBit p' = u.testBit n') : False := by
    cases hs : sign u <;> simp only [qrn, hs, Bool.false_eq_true, ite_false, ite_true,
      Nat.testBit_xor, hmp, hmn, heq] at h1 h2
    · exact Bool.noConfusion (h1.symm.trans h2)
    · exact Bool.noConfusion (h1.symm.trans h2)
  induction ws generalizing idx p n seenP seenN acc with
  | nil =>
    unfold q10j
    by_cases h0 : (Nat.beq p 0 || Nat.beq n 0) = true
    · simp only [h0, ite_true]; exact hAcc
    · simp only [h0, Bool.false_eq_true, ite_false]
      simp only [Bool.or_eq_true, Nat.beq_eq, not_or] at h0
      obtain ⟨p', hp'⟩ := nonempty h0.1
      obtain ⟨n', hn'⟩ := nonempty h0.2
      by_cases hseen : seenP = 0 ∧ seenN = 0
      · rcases hseen with ⟨rfl, rfl⟩
        simpa using hAcc
      · have hne : seenP ≠ 0 ∨ seenN ≠ 0 := by
          by_cases hp0 : seenP = 0
          · exact Or.inr (fun hn0 => hseen ⟨hp0, hn0⟩)
          · exact Or.inl hp0
        have hok := (hAct p' n' hp' hn').2 hne (fun _ h => False.elim (List.not_mem_nil h))
        constructor
        · intro j hj
          rw [Nat.testBit_or, Bool.or_eq_true] at hj
          exact hj.elim (hAcc.1 j) (hok.1 j)
        · intro j hj
          rw [Nat.testBit_or, Bool.or_eq_true] at hj
          exact hj.elim (hAcc.2 j) (hok.2 j)
  | cons w rest ih =>
    unfold q10j
    by_cases h0 : (Nat.beq p 0 || Nat.beq n 0) = true
    · simp only [h0, ite_true]; exact hAcc
    · simp only [h0, Bool.false_eq_true, ite_false, qaq]
      have hidxLt : idx < all.length := by
        by_contra hge
        have : all.drop idx = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
        rw [this] at hDrop; cases hDrop
      have hwEq : all.getD idx 0 = w := by
        have hcons := List.drop_eq_getElem_cons hidxLt
        rw [hDrop] at hcons
        have := (List.cons.inj hcons).1
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt] using this.symm
      have hDrop' : all.drop (idx + 1) = rest := by
        have hcons := List.drop_eq_getElem_cons hidxLt
        rw [hDrop] at hcons
        exact (List.cons.inj hcons).2.symm
      have hA1 : (∀ j, (q10j rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc).1.testBit j = true →
            sign (all.getD j 0) = false) ∧
          (∀ j, (q10j rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc).2.testBit j = true →
            sign (all.getD j 0) = true) := by
        apply ih hDrop' hAcc
        intro p' n' hp' hn'
        rw [Nat.testBit_and, Bool.and_eq_true] at hp' hn'
        have ha := hAct p' n' hp'.1 hn'.1
        constructor
        · intro hsz
          obtain ⟨hmem, hmp, hmn, h1, h2⟩ := ha.1 hsz
          rcases List.mem_cons.mp hmem with heq | hrest
          · rw [heq] at h1 h2
            exact False.elim (sepNe hmp hmn h1 h2 (hp'.2.trans hn'.2.symm))
          · exact ⟨hrest, hmp, hmn, h1, h2⟩
        · intro hne hall
          apply ha.2 hne
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hrest
          · exact hp'.2.trans hn'.2.symm
          · exact hall u hrest
      have hA2 : (∀ j, (q10j rest (idx + 1) (p ^^^ (p &&& w)) (n ^^^ (n &&& w)) seenP seenN
            (q10j rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc)).1.testBit j = true →
            sign (all.getD j 0) = false) ∧
          (∀ j, (q10j rest (idx + 1) (p ^^^ (p &&& w)) (n ^^^ (n &&& w)) seenP seenN
            (q10j rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc)).2.testBit j = true →
            sign (all.getD j 0) = true) := by
        apply ih hDrop' hA1
        intro p' n' hp' hn'
        have hp0 := qot hp'
        have hn0 := qot hn'
        have ha := hAct p' n' hp0.1 hn0.1
        constructor
        · intro hsz
          obtain ⟨hmem, hmp, hmn, h1, h2⟩ := ha.1 hsz
          rcases List.mem_cons.mp hmem with heq | hrest
          · rw [heq] at h1 h2
            exact False.elim (sepNe hmp hmn h1 h2 (hp0.2.trans hn0.2.symm))
          · exact ⟨hrest, hmp, hmn, h1, h2⟩
        · intro hne hall
          apply ha.2 hne
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hrest
          · exact hp0.2.trans hn0.2.symm
          · exact hall u hrest
      by_cases hsz : (Nat.beq seenP 0 && Nat.beq seenN 0) = true
      · simp only [hsz, ite_true]
        simp only [Bool.and_eq_true, Nat.beq_eq] at hsz
        have bitTest (j : Nat) : (1 <<< idx).testBit j = true → j = idx := by
          intro h
          rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at h
          exact (decide_eq_true_eq.mp h).symm
        have hA3 := ih hDrop' hA2 (p := p &&& w) (n := n ^^^ (n &&& w)) (seenP := 1 <<< idx) (seenN := 0) (by
          intro p' n' hp' hn'
          rw [Nat.testBit_and, Bool.and_eq_true] at hp'
          have hn0 := qot hn'
          obtain ⟨hmem, hmp, hmn, h1, h2⟩ := (hAct p' n' hp'.1 hn0.1).1 hsz
          constructor
          · intro hc
            have : (1 <<< idx) ≠ 0 := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos idx |>.ne'
            exact False.elim (this hc.1)
          · intro _ hall
            have hfw : f p' n' = w := by
              rcases List.mem_cons.mp hmem with heq | hrest
              · exact heq
              · exact False.elim (sepNe hmp hmn h1 h2 (hall _ hrest))
            rw [hfw] at h1
            have hsw : sign w = false := by
              cases hs : sign w with
              | false => rfl
              | true =>
                simp only [qrn, hs, ite_true, Nat.testBit_xor, hmp, hp'.2] at h1
                simp at h1
            exact ⟨fun j hj => by rw [bitTest j hj, hwEq]; exact hsw, fun j hj => by simp at hj⟩)
        apply ih hDrop' hA3
        intro p' n' hp' hn'
        have hp0 := qot hp'
        rw [Nat.testBit_and, Bool.and_eq_true] at hn'
        obtain ⟨hmem, hmp, hmn, h1, h2⟩ := (hAct p' n' hp0.1 hn'.1).1 hsz
        constructor
        · intro hc
          have : (1 <<< idx) ≠ 0 := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos idx |>.ne'
          exact False.elim (this hc.2)
        · intro _ hall
          have hfw : f p' n' = w := by
            rcases List.mem_cons.mp hmem with heq | hrest
            · exact heq
            · exact False.elim (sepNe hmp hmn h1 h2 (hall _ hrest))
          rw [hfw] at h1
          have hsw : sign w = true := by
            cases hs : sign w with
            | true => rfl
            | false =>
              simp only [qrn, hs, Bool.false_eq_true, ite_false] at h1
              rw [hp0.2] at h1; simp at h1
          exact ⟨fun j hj => by simp at hj, fun j hj => by rw [bitTest j hj, hwEq]; exact hsw⟩
      · simp only [hsz, ite_false]
        exact hA2
theorem q0 {mask : Nat} {c : { rows : List Nat // rows.length = 24 }}
    {all xs : List Nat} {idx fpMask fnMask ambig : Nat} {sign : Nat → Bool} {k : List Nat → Bool}
    (hDrop : all.drop idx = xs)
    (hMask : (∀ j, fpMask.testBit j = true → sign (all.getD j 0) = false) ∧
      (∀ j, fnMask.testBit j = true → sign (all.getD j 0) = true))
    (hok : qc mask c fpMask fnMask xs idx ambig k = true) :
    k (xs.map (fun w => PackedRect.rectW (q110 c (qrn mask sign w)))) = true := by
  induction xs generalizing idx ambig k with
  | nil => exact hok
  | cons w rest ih =>
    have hidxLt : idx < all.length := by
      by_contra hge
      have : all.drop idx = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
      rw [this] at hDrop; cases hDrop
    have hwEq : all.getD idx 0 = w := by
      have hcons := List.drop_eq_getElem_cons hidxLt
      rw [hDrop] at hcons
      have := (List.cons.inj hcons).1
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt] using this.symm
    have hDrop' : all.drop (idx + 1) = rest := by
      have hcons := List.drop_eq_getElem_cons hidxLt
      rw [hDrop] at hcons
      exact (List.cons.inj hcons).2.symm
    unfold qc at hok
    cases hfp : fpMask.testBit idx
    · cases hfn : fnMask.testBit idx
      · simp only [hfp, hfn, Bool.false_eq_true, ite_false] at hok
        cases ambig with
        | zero => simp at hok
        | succ ambig =>
          simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false, qaq] at hok
          have r := ih hDrop' hok
          rcases Bool.and_eq_true_iff.mp r with ⟨rP, rN⟩
          cases hs : sign w
          · simpa [qrn, hs] using rP
          · simpa [qrn, hs] using rN
      · simp only [hfp, hfn, Bool.false_eq_true, ite_false, ite_true, qaq] at hok
        have hs : sign w = true := by rw [← hwEq]; exact hMask.2 idx hfn
        simpa [qrn, hs] using ih hDrop' hok
    · simp only [hfp, ite_true, qaq] at hok
      have hs : sign w = false := by rw [← hwEq]; exact hMask.1 idx hfp
      simpa [qrn, hs] using ih hDrop' hok
theorem qf5 {mask goal fuel : Nat} {c : { rows : List Nat // rows.length = 24 }} {ws : List Nat}
    (goalMask : q1r1 mask goal) (ok : q1pf mask goal c) (tight : ws.length = fuel)
    (viable : qsl mask goal (fuel, 1, ws, [])) :
    qat mask goal c ws = false := by
  obtain ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qkl live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + 1 ≤ k + 1 at card
  have hk : ws.toFinset.card + 1 = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  obtain ⟨sign, skw⟩ := q6o live hk
  have rectTrue := q1 ok nd skw
  obtain ⟨f, hf, _⟩ := skw
  apply Bool.eq_false_iff.mpr
  intro hbad
  have negInfo {x : Nat} (hx : (mask ^^^ goal).testBit x = true) :
      mask.testBit x = true ∧ goal.testBit x = false := by
    rw [Nat.testBit_xor] at hx
    have imp := fun ht : goal.testBit x = true => qbm goalMask ht
    cases hm : mask.testBit x <;> cases ht : goal.testBit x <;> simp_all
  have hU := qc1 (all := ws) (sign := sign) (f := f) (ws := ws) (idx := 0)
    (p := goal) (n := mask ^^^ goal) (seenP := 0) (seenN := 0) (acc := (0, 0))
    (by simp) ⟨fun j h => by simp at h, fun j h => by simp at h⟩ (fun p' n' hp' hn' => by
      have pm := qbm goalMask hp'
      have nm := negInfo hn'
      have fspec := hf p' n' pm hp' nm.1 nm.2
      exact ⟨fun _ => ⟨List.mem_toFinset.mp fspec.1, pm, nm.1, fspec.2.1, fspec.2.2⟩,
        fun hne _ => False.elim (hne.elim (fun h => h rfl) (fun h => h rfl))⟩)
  unfold qat at hbad
  dsimp only at hbad
  by_cases hcon : (Nat.beq ((q10j ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
      (q10j ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) 0) = false
  · have hne : ((q10j ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (q10j ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) ≠ 0 := by
      intro hz; simp [hz] at hcon
    have hex : ∃ j, ((q10j ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (q10j ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2).testBit j = true := by
      by_contra! hall
      apply hne; apply Nat.eq_of_testBit_eq; intro i; simp [hall i]
    obtain ⟨j, hj⟩ := hex
    rw [Nat.testBit_and, Bool.and_eq_true] at hj
    exact Bool.noConfusion ((hU.1 j hj.1).symm.trans (hU.2 j hj.2))
  · have hzt : Nat.beq ((q10j ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (q10j ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) 0 = true := by
      cases h : Nat.beq _ 0 <;> simp_all
    simp only [hzt, Bool.not_true, Bool.false_eq_true, ite_false] at hbad
    have contra := q0 (all := ws) (idx := 0) (by simp) hU hbad
    simp [rectTrue] at contra
def qe9 (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      qjn tag.1 (fun up => qjn tag.2 (fun down =>
        next (fun tail => k ((up, down) :: tail))))) tags) use
theorem qa2 (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    qe9 tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a, b⟩ := tag
    change qjn a (fun up => qjn b (fun down =>
      qe9 rest (fun tail => use ((up, down) :: tail)))) = _
    simp only [qaq, ih]
def q1l (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2
def qk6 (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))
def qgk (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0, 0, 0))
    (fun tag _ more k =>
      qjn (q1l directed full tag) (fun column =>
        more (fun acc =>
          qjn (acc.1 ||| column) (fun once =>
            qjn (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              qjn (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once, twice, thrice)))))))
    tags) use
theorem qa7 (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : qgk directed full tags use =
    use (tags.foldr (fun tag acc => qk6 acc (q1l directed full tag)) (0, 0, 0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change qjn (q1l directed full tag) (fun column =>
      qgk directed full tags (fun acc =>
        qjn (acc.1 ||| column) (fun once =>
          qjn (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            qjn (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once, twice, thrice)))))) = _
    simp only [qaq, ih]
    rfl
def qqn (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      qjn (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset + shift))) 8) value 0
def qhf (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else q1l directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else q1l directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  qjn ((rest ||| q1l directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [q1s7 sample.1 18 (qqn missing)])
def qgi (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)
theorem qky {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : q1r1 mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : qgi mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code, _, check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := qs7 live ((qbm masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, q13w] using pair)
    simp [q13w, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word, mem, on, off⟩ := qjg live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode, on, off] at pair
def q13d (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel, remNot, ws, _) := state
  ws.length + remNot > fuel + 1 ||
    ((remNot != 0 || !ws.contains goal) &&
      (fuel == 0 ||
        (if remNot == 0 then
           !qlm true ws goal (mask ^^^ goal) ||
           cut state ||
           (if ws.length == fuel + 1 then
              chart.any (fun c => !PackedRect.rectOK1 (ws.map (q110 c)))
            else false)
         else
           !qlm false ws goal (mask ^^^ goal) ||
           cut state ||
           (if remNot == 1 then
              (let miss := qqt ws goal (mask ^^^ goal)
               !qlm true ws miss.2 miss.1) ||
              (if ws.length == fuel then
                 chart.any (fun c => qat mask goal c ws)
               else false)
            else false))))
def qi0 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel, remNot, ws, _) := state
  ws.length + remNot > fuel + 1 ||
    ((remNot != 0 || !ws.contains goal) &&
      (fuel == 0 ||
        (if remNot == 0 then
           cut state ||
           (if ws.length == fuel + 1 then
              chart.any (fun c => !PackedRect.rectOK1 (ws.map (q110 c)))
            else false) ||
           !qlm true ws goal (mask ^^^ goal)
         else
           cut state ||
           (if remNot == 1 then
              (if ws.length == fuel then
                 chart.any (fun c => qat mask goal c ws)
               else false) ||
              (let miss := qqt ws goal (mask ^^^ goal)
               !qlm true ws miss.2 miss.1)
            else false) ||
           !qlm false ws goal (mask ^^^ goal))))
theorem q32 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
    qi0 mask goal chart cut state = q13d mask goal chart cut state := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  unfold qi0 q13d
  dsimp only
  congr 1; congr 1; congr 1
  cases remNot with
  | zero =>
    simp only [beq_self_eq_true, ite_true]
    cases qlm true ws goal (mask ^^^ goal) <;> cases cut (fuel, 0, ws, history) <;> simp
  | succ r =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false]
    cases r with
    | zero =>
      simp only [beq_self_eq_true, ite_true]
      cases qlm false ws goal (mask ^^^ goal) <;> cases cut (fuel, 1, ws, history) <;>
        cases (if ws.length == fuel then chart.any (fun c => qat mask goal c ws) else false) <;>
        cases qlm true ws (qqt ws goal (mask ^^^ goal)).2 (qqt ws goal (mask ^^^ goal)).1 <;> simp
    | succ r =>
      cases qlm false ws goal (mask ^^^ goal) <;> cases cut (fuel, r + 2, ws, history) <;> simp
def qjp (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1
def qt7 (n fuel remNot token : Nat) : Bool :=
  let op := token / 4 % 3
  let nextRem := if op == 2 then remNot - 1 else remNot
  qjp n op (token % 4) + nextRem > (fuel - 1) + 1
def q1hx (ws : List Nat) (op keep x y : Nat) : List Nat :=
  q16g (op == 2 || keep.testBit 1) y (q16g (keep.testBit 0) x ws)
def qor (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x
def qd3 (mask : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (a b op keep x y out : Nat) : Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, remNot, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    let nextRem := if op == 2 then remNot - 1 else remNot
    some (fuel - 1, nextRem, qsc out (q1hx ws op keep x y), (out, x, y) :: history)
theorem q7i {mask a b op keep : Nat} {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.2.1.getD a 0
    let y := state.2.2.1.getD b 0
    qd3 mask state a b op keep x y (qor mask op x y) =
      qp3 mask (q12n a b op keep) state := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨keepEq, opEq, aEq, bEq⟩ := qad (a := a) hb hop hk
  simp only [qp3, keepEq, opEq, aEq, bEq]
  rfl
def qn8 (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, q1s7 positive width i, q1s7 negative width i) :: next (i + 1)) stock) 0
def qqe (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token
def qtb (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank
def qkn (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank
def qrv (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4 * 3 * 64)) (0, 0, 0)
  let y := bank.getD (token / (4 * 3) % 64) (0, 0, 0)
  let tag := (qor mask op x.1 y.1, qor full op x.2.1 y.2.1, qor full op x.2.2 y.2.2)
  qkn tag (qtb (op == 2 || keep.testBit 1) y.1 (qtb (keep.testBit 0) x.1 bank))
def qij (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then qqe root token
      else qrv mask (q192 width) token (previous (parent - 1))) (fuel + 1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags
def qm8 (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& q192 512) ||| (tail <<< 512)) ws
def qkj (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n
def qpn (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (512 * a)) ||| (if right then 0 else 1 <<< (512 * b))
def qgz (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    qjn code (fun code =>
      qjn (code &&& 511) (fun p =>
        qjn (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))
theorem qny {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (qm8 ws).testBit (512 * i + row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& q192 512) ||| (qm8 ws <<< 512)).testBit (512 * i + row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [q192, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512 * i.succ + row := by omega
      have offset : 512 * i.succ + row - 512 = 512 * i + row := by omega
      have past : ¬ 512 * i.succ + row < 512 := by omega
      simp [crossed, offset, q192, Nat.testBit_two_pow_sub_one, past, ih hi]
theorem qo8 {length i : Nat} (inside : i < length) :
    (qkj length).testBit (512 * i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (qkj length <<< 512)).testBit (512 * i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512 * i.succ := by omega
      have offset : 512 * i.succ - 512 = 512 * i := by omega
      simp [crossed, offset, ih hi]
def q5f (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat))
    (tags : List (Nat × Nat)) : Bool :=
  let (fuel, remNot, ws, _) := state
  let n := ws.length
  (n ≤ 64) && (remNot != 0 || !ws.contains goal) &&
  qjn (qm8 ws) (fun packed =>
    qjn (qkj n) (fun marks =>
      qe9 tags (fun tags =>
    qjn (q192 sample.2) (fun full =>
      qgk false full tags (fun normal =>
        qgk true full tags (fun tight =>
          let visit := fun a b op retains =>
            qjn (ws.getD a 0) (fun x =>
              qjn (ws.getD b 0) (fun y =>
                qjn (qor mask op x y) (fun out =>
                  if out == 0 || out == mask || ws.contains out then true else
                    let xs := tags.getD a (0, 0)
                    let ys := tags.getD b (0, 0)
                    qjn (qor full op xs.1 ys.1) (fun up =>
                      qjn (qor full op xs.2 ys.2) (fun down =>
                        let nextRem := if op == 2 then remNot - 1 else remNot
                        let directed := nextRem == 0
                        q113 0 retains (fun keep =>
                          let token := q12n a b op keep
                          if qt7 n fuel remNot token then true else
                            let pairs := qhf sample full normal tight xs ys (up, down) directed op keep
                            let erased := qpn a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                            if qgz mask goal packed marks erased out directed pairs then true
                            else match qd3 mask state a b op keep x y out with
                            | none => true
                            | some (cfuel, crem, cws, chist) => qf8 cws (fun forced =>
                              let child := (cfuel, crem, forced, chist)
                              reference token child || qi0 mask goal chart cut child)))))))
          if remNot == 0 then
            let binRet := if n > fuel then 1 else if n == fuel then 3 else 4
            q113 0 n (fun a =>
              q113 (a + 1) (n - (a + 1)) (fun b =>
                q113 0 2 (fun op => visit a b op binRet)))
          else
            let r := remNot - 1
            let unRet := if n + r > fuel then 0 else if n + r == fuel then 1 else 2
            let binRet := if n + r > fuel then 0 else if n + r == fuel then 1 else if n + r + 1 == fuel then 3 else 4
            q113 0 n (fun a =>
              visit a a 2 unRet && q113 (a + 1) (n - (a + 1)) (fun b =>
                q113 0 2 (fun op => visit a b op binRet)))))))))
def qsw (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)
theorem qbb {mask : Nat} {ws : List Nat} (ok : qsw mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, q1r1 mask w := by
  simp only [qsw, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩
def qkq (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat))))
    (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, remNot, ws, history) => qf8 ws (fun forced =>
      qsw mask forced && q5f mask goal chart cut
        (q1rl count states moves links (i + 1)) (fuel, remNot, forced, history) sample (tags i))
def qhk (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat))
    (reference : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel remNot : Nat) : Bool :=
  q113 0 (2 ^ stock.length) fun token =>
    let state := q128 stock fuel remNot token
    !qcx witnesses state.2.2.1 || q13d mask goal chart cut state || reference token state
theorem qlx {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : q1r1 mask goal) (chartOK : ∀ c, chart = some c → q1pf mask goal c)
    (viable : qsl mask goal state) (noCut : cut state = false) :
    q13d mask goal chart cut state = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  have ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qkl live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + remNot ≤ k + 1 at card
  have fit : ¬ ws.length + remNot > fuel + 1 := by omega
  cases remNot with
  | zero =>
    have fit0 : ¬ ws.length > fuel + 1 := by omega
    by_cases hz : fuel = 0
    · have kz : k = 0 := by omega
      subst k
      obtain ⟨_, eq, _⟩ := live
      have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
      simp [q13d, fit0, hm]
    · have dir := q73 (directed := true) masked live (fun _ => rfl)
      by_cases tight : ws.length = fuel + 1
      · have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (q110 c))) = false := by
          cases opt : chart with
          | none => rfl
          | some c =>
            have vt : qsl mask goal (fuel, 0, ws, []) := viable
            have ok := qqv (chartOK c opt) tight vt
            simp [ok]
        simp [q13d, fit0, hz, tight, dir, noCut, noChart]
      · simp [q13d, fit0, hz, tight, dir, noCut]
  | succ rem =>
    have hpos : fuel ≠ 0 := by
      intro hz; subst hz
      have kz : k = 0 := by omega
      subst k
      obtain ⟨h0, _, _⟩ := live
      exact Nat.succ_ne_zero rem h0
    have hne0 : (rem + 1 == 0) = false := by simp
    have hne0' : (rem + 1 != 0) = true := by simp
    have sep := q73 (directed := false) masked live (by simp)
    cases rem with
    | zero =>
      have ch1 := qfa masked live
      by_cases tight : ws.length = fuel
      · have noChart : chart.any (fun c => qat mask goal c ws) = false := by
          cases opt : chart with
          | none => rfl
          | some c =>
            have vt : qsl mask goal (fuel, 1, ws, []) := viable
            have ok := qf5 masked (chartOK c opt) tight vt
            simp [ok]
        simp [q13d, fit, hpos, tight, sep, ch1, noCut, noChart]
      · simp [q13d, fit, hpos, tight, sep, ch1, noCut]
    | succ rem =>
      simp [q13d, fit, hpos, sep, noCut]
theorem q9g (w : Nat) (ws : List Nat) :
    (qsc w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: qsc w ws).length = _
    split <;> simp [ih]
theorem qdz (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (q16g keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [q16g]
theorem qkc {mask token : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : qp3 mask token state = some child)
    (wide : qt7 state.2.2.1.length state.1 state.2.1 token = true) :
    child.2.2.1.length + child.2.1 > child.1 + 1 := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 64)
  let j := token / (4 * 3) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let a := keep.testBit 0
  let b := op == 2 || keep.testBit 1
  let rest := q16g b y (q16g a x ws)
  let nextRem := if op == 2 then remNot - 1 else remNot
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then remNot == 0 || i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qsc z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, nextRem, qsc z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  rw [← eq]
  change (qsc z rest).length + nextRem > fuel - 1 + 1
  rw [q9g]
  have h1 := qdz a x ws
  have h2 := qdz b y (q16g a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 + nextRem > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega
theorem qq3 {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ q16g keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [q16g, nd.mem_erase_iff, and_comm] using h
  · simpa [q16g] using h
theorem qj5 {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (q16g keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd
theorem qa {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : qgz mask goal (qm8 ws) (qkj ws.length)
      (qpn a b left right) out directed pairs = true) :
    qgi mask goal directed
      (out :: q16g right (ws.getD b 0) (q16g left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code, mem, verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code, mem, ?_⟩
  simp only [qaq, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp, hn⟩, neg⟩, List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := qq3 (qj5 nd left (ws.getD a 0)) later
  have leftMem := qq3 nd rightMem.1
  obtain ⟨i, inside, eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (qpn a b left right).testBit (512 * i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512 * j)).testBit (512 * i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512 * j ≠ 512 * i by omega]
    simp [qpn, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := qkj ws.length
  let signal := qm8 ws
  have mark : marks.testBit (512 * i) = true := qo8 inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512 * i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, qny inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512 * i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ qpn a b left right)).testBit (512 * i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px, nx, pt, nt, Nat.testBit_and, Nat.testBit_xor, mark, omitted, p, n] at h ⊢
theorem qki {mask goal a b op keep out : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : q1r1 mask goal) (viable : qsl mask goal child)
    (parent : state.2.2.1.Nodup) (eval : qd3 mask state a b op keep
      (state.2.2.1.getD a 0) (state.2.2.1.getD b 0) out = some child) (pairs : List Nat) :
    qgz mask goal (qm8 state.2.2.1) (qkj state.2.2.1.length)
      (qpn a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      ((if op == 2 then state.2.1 - 1 else state.2.1) == 0) pairs = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := qa parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := q1hx ws op keep x y
  let nextRem := if op == 2 then remNot - 1 else remNot
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qsc out bank, (out, x, y) :: history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h, h'] at eval
  have eq : (fuel - 1, nextRem, qsc out bank, (out, x, y) :: history) = child := by simpa [h, h'] using eval
  subst child
  obtain ⟨nd, k, cap, live⟩ := viable
  have same : (out :: bank).toFinset = (qsc out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, qe0]
  have openBank := qky (pairs := pairs) (directed := nextRem == 0) masked
    (show LiveWord mask goal k nextRem (out :: bank).toFinset by rwa [same])
    (fun h0 => beq_iff_eq.mp h0)
  exact Bool.noConfusion (closed.symm.trans openBank)
theorem qs2 {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {ref : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : q5f mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ state.2.1 ≠ 0 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : qp3 mask (q12n a b op keep) state = some child)
    (masked : q1r1 mask goal) (viable : qsl mask goal child) (nd : state.2.2.1.Nodup)
    (openChild : q13d mask goal chart cut child = false) :
    ref (q12n a b op keep) child = true := by
  have narrow : qt7 state.2.2.1.length state.1 state.2.1 (q12n a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := qkc eval h
    obtain ⟨f, rn, w, path⟩ := child
    simp [q13d, tooMany] at openChild
  have openChild' : qi0 mask goal chart cut child = false := by
    rwa [q32]
  have fuelPos : 0 < state.1 := by
    obtain ⟨f, rn, w, h⟩ := state
    change 0 < f
    by_contra hf
    have hf0 : f = 0 := by omega
    simp [qp3, hf0] at eval
  obtain ⟨fuel, remNot, ws, history⟩ := state
  dsimp only at ha legal eval nd narrow fuelPos
  have notStale : ∀ {x y out : Nat},
      qd3 mask (fuel, remNot, ws, history) a b op keep x y out = some child →
      (out == 0 || out == mask || ws.contains out) = false := by
    intro x y out hd
    by_contra hst
    have hst' : (out == 0 || out == mask || ws.contains out) = true := by
      cases h : (out == 0 || out == mask || ws.contains out) <;> simp_all
    unfold qd3 at hd
    simp only [qd3] at *
    simp at hd
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hst'
    rcases hst' with (h | h) | h <;> simp_all
  have tbSmall : (0 : Nat).testBit 0 = false ∧ (0 : Nat).testBit 1 = false ∧
      (1 : Nat).testBit 0 = true ∧ (1 : Nat).testBit 1 = false ∧
      (2 : Nat).testBit 0 = false ∧ (2 : Nat).testBit 1 = true ∧
      (3 : Nat).testBit 0 = true ∧ (3 : Nat).testBit 1 = true := by decide
  simp only [q5f, qa2, qaq, qa7,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have body := checked.2
  cases remNot with
  | zero =>
    simp only [beq_self_eq_true, ite_true] at body
    rcases legal with ⟨_, _, hne, _⟩ | ⟨ab, hb, hop, hk⟩
    · exact False.elim (hne rfl)
    · have fields := q7i (mask := mask) (state := (fuel, 0, ws, history))
        (a := a) (b := b) (op := op) (keep := keep) (by omega) (by omega) hk
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qjp ws.length op keep ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := qad (a := a) (by omega : b < 64) (by omega : op < 3) hk
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        have h : qjp ws.length op keep ≤ fuel - 1 + 1 := by
          simpa [qt7, ke, oe, hop2] using narrow
        omega
      have hkRet : keep < (if ws.length > fuel then 1 else if ws.length == fuel then 3 else 4) := by
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        simp only [qjp, hop2, Bool.false_or] at hfit
        have hlen : 2 ≤ ws.length := by omega
        split
        · have : keep = 0 := by
            rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl <;>
              simp [tbSmall] at hfit <;> omega
          omega
        · split
          · have hwf : ws.length = fuel := beq_iff_eq.mp ‹_›
            have : keep < 3 := by
              rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl <;>
                simp [tbSmall] at hfit <;> omega
            exact this
          · exact hk
      have atA := qk9 body (i := a) (Nat.zero_le _) (by simpa using ha)
      have atB := qk9 atA (i := b) (by omega) (by omega)
      have atOp := qk9 atB (i := op) (Nat.zero_le _) (by simpa using hop)
      simp only [nst, Bool.false_eq_true, ite_false] at atOp
      have atKeep := qk9 atOp (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qki (state := (fuel, 0, ws, history)) masked viable nd direct
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, q8m, early, openChild', Bool.or_false] using atKeep
  | succ rem =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false] at body
    have atA := qk9 body (i := a) (Nat.zero_le _) (by simpa using ha)
    rcases Bool.and_eq_true_iff.mp atA with ⟨unary, binary⟩
    rcases legal with ⟨rfl, rfl, _, hk⟩ | ⟨ab, hb, hop, hk⟩
    · have fields := q7i (mask := mask) (state := (fuel, rem + 1, ws, history))
        (a := a) (b := a) (op := 2) (keep := keep) (by omega) (by decide) (by omega)
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qjp ws.length 2 keep + rem ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := qad (a := a) (by omega : a < 64) (by decide : 2 < 3) (by omega : keep < 4)
        have h : qjp ws.length 2 keep + rem ≤ fuel - 1 + 1 := by
          simpa [qt7, ke, oe] using narrow
        omega
      have hkRet : keep < (if ws.length + (rem + 1 - 1) > fuel then 0 else if ws.length + (rem + 1 - 1) == fuel then 1 else 2) := by
        simp only [qjp, beq_self_eq_true, Bool.true_or, ite_true, Nat.sub_zero] at hfit
        have hlen : 1 ≤ ws.length := by omega
        have hsub : rem + 1 - 1 = rem := by omega
        rw [hsub]
        split
        · rcases (show keep = 0 ∨ keep = 1 by omega) with rfl | rfl <;> simp [tbSmall] at hfit <;> omega
        · split
          · have hwf : ws.length + rem = fuel := beq_iff_eq.mp ‹_›
            rcases (show keep = 0 ∨ keep = 1 by omega) with rfl | rfl <;> simp [tbSmall] at hfit <;> omega
          · exact hk
      simp only [nst, Bool.false_eq_true, ite_false] at unary
      have atKeep := qk9 unary (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qki (state := (fuel, rem + 1, ws, history)) masked viable nd direct
      simp only [beq_iff_eq] at early
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, q8m, early, openChild', Bool.or_false] using atKeep
    · have fields := q7i (mask := mask) (state := (fuel, rem + 1, ws, history))
        (a := a) (b := b) (op := op) (keep := keep) (by omega) (by omega) hk
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qjp ws.length op keep + (rem + 1) ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := qad (a := a) (by omega : b < 64) (by omega : op < 3) hk
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        have h : qjp ws.length op keep + (rem + 1) ≤ fuel - 1 + 1 := by
          simpa [qt7, ke, oe, hop2] using narrow
        omega
      have hkRet : keep < (if ws.length + (rem + 1 - 1) > fuel then 0
          else if ws.length + (rem + 1 - 1) == fuel then 1
          else if ws.length + (rem + 1 - 1) + 1 == fuel then 3 else 4) := by
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        simp only [qjp, hop2, Bool.false_or] at hfit
        have hlen : 2 ≤ ws.length := by omega
        have hsub : rem + 1 - 1 = rem := by omega
        rw [hsub]
        split
        · rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl <;>
            simp [tbSmall] at hfit <;> omega
        · split
          · have hwf : ws.length + rem = fuel := beq_iff_eq.mp ‹_›
            rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl <;>
              simp [tbSmall] at hfit <;> omega
          · split
            · have hwf : ws.length + rem + 1 = fuel := beq_iff_eq.mp ‹_›
              rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl <;>
                simp [tbSmall] at hfit <;> omega
            · exact hk
      have atB := qk9 binary (i := b) (by omega) (by omega)
      have atOp := qk9 atB (i := op) (Nat.zero_le _) (by simpa using hop)
      simp only [nst, Bool.false_eq_true, ite_false] at atOp
      have atKeep := qk9 atOp (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qki (state := (fuel, rem + 1, ws, history)) masked viable nd direct
      simp only [beq_iff_eq] at early
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, q8m, early, openChild', Bool.or_false] using atKeep
theorem qbs {mask token : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : qp3 mask token state = some child)
    (masked : ∀ w ∈ state.2.2.1, q1r1 mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.2.1, q1r1 mask w := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := q16g (op == 2 || keep.testBit 1) y (q16g (keep.testBit 0) x ws)
  let nextRem := if op == 2 then remNot - 1 else remNot
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qsc z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, nextRem, qsc z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega, ?_⟩
  have read (i : Nat) : qfo mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : q1r1 mask z := by
    apply qta masked
    unfold z
    split
    · exact Or.inr ⟨x, y, read _, read _, Or.inl rfl⟩
    split
    · exact Or.inr ⟨x, y, read _, read _, Or.inr rfl⟩
    · exact Or.inl ⟨x, read _, rfl⟩
  intro w hw
  rcases qe0.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply qou (keep.testBit 0) x ws w
    exact qou (op == 2 || keep.testBit 1) y _ w other
def qrb (mask goal : Nat) (width : Nat)
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, q1mv mask goal select ∧
      ∀ w, q1r1 mask w → q1q6 m w = q1gq select w
def q1eq (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) :
    Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray
def qe {width : Nat} (mask goal : Nat)
    (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& q192 width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      q1q6 move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    q1q6 move mask = mask ∧ q1q6 move goal = goal
def qaa {width : Nat} (mask goal : Nat)
    (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& q192 width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      q1q6 move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    q1q6 move mask = mask ∧ q1q6 move goal = goal)
theorem qn {width : Nat} {mask goal : Nat}
    {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : qaa mask goal entry = true) : qe mask goal entry := by
  rcases entry with ⟨move, select, inverse⟩
  unfold qe
  exact of_decide_eq_true ok
theorem q98 {width : Nat} {mask goal : Nat}
    {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
    (ok : cert.all (qaa mask goal) = true) :
    qrb mask goal width (q1eq cert) := by
  intro i m get
  simp only [q1eq, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move, select, inverse⟩
    obtain ⟨left, right, bm, gm, basis, mm, mg⟩ :=
      qn (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, q8g left right bm gm basis mm mg⟩
theorem qwf {mask goal : Nat} {width count : Nat}
    {states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (bounds : q1r1 (q192 width) mask)
    (valid : qrb mask goal width moves)
    (masked : ∀ w ∈ state.2.2.1, q1r1 mask w)
    (ok : q1rl count states moves links parent token state = true)
    {k : Nat} (live : LiveWord mask goal k state.2.1 state.2.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧ saved.2.1 = state.2.1 ∧
      LiveWord mask goal k saved.2.1 saved.2.2.1.toFinset := by
  unfold q1rl at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      obtain ⟨⟨hf, hr⟩, last⟩ := finish
      refine ⟨destination, saved, hd, eq, hf, hr, ?_⟩
      rw [hr]
      split at last
      · have same : saved.2.2.1 = state.2.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select, auto, agree⟩ := valid _ _ hm
          have same : saved.2.2.1 = ql5 m state.2.2.1 := beq_iff_eq.mp last
          rw [same, qp6 (fun w hw => agree w (masked w hw))]
          exact qai auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))
theorem qoa {mask goal : Nat} {width fuel remInit count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : q1r1 (q192 width) mask)
    (goalMask : q1r1 mask goal)
    (chartOK : ∀ c, chart = some c → q1pf mask goal c)
    (cutSound : ∀ s, qsl mask goal s → cut s = false)
    (autos : qrb mask goal width moves)
    (verified : q113 0 count (qkq mask goal chart cut count
      (q15m mask stock fuel remInit forest) moves links sample tags) = true) :
    ∀ cap i saved, i < count → q15m mask stock fuel remInit forest i = some saved →
      saved.1 = cap → ∀ k, k ≤ cap → ¬LiveWord mask goal k saved.2.1 saved.2.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k kBound live
    rcases s with ⟨remaining, remNot, words, history⟩
    let s : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, remNot, words, history)
    let states := q15m mask stock fuel remInit forest
    change states i = some s at stateEq
    have checked := qk9 verified (Nat.zero_le i) (by simpa using iBound)
    change qkq mask goal chart cut count states moves links sample tags i = true at checked
    simp only [qkq, stateEq, q8m, Bool.and_eq_true] at checked
    obtain ⟨nd, masked⟩ := qbb checked.1
    have ok := checked.2
    have viable : qsl mask goal s := ⟨nd, k, sFuel ▸ kBound, live⟩
    have scanned := ok
    simp only [q5f, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases qk7 wide viable with ⟨hr0, hit⟩ | ⟨child, possible, cv⟩
    · change remNot = 0 at hr0
      have hmem : words.contains goal = true := List.contains_iff_mem.mpr hit
      change (remNot != 0 || !words.contains goal) = true at absent
      rw [hr0, hmem] at absent
      simp at absent
    obtain ⟨a, b, op, keep, ha, legal, eval⟩ := possible
    have r := qs2 ok ha legal eval goalMask cv nd (qlx goalMask chartOK cv (cutSound _ cv))
    have ⟨less, cm⟩ := qbs eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_, k', fits, clive⟩ := cv
    obtain ⟨j, dest, bound, restore, fuelEq, _, tail⟩ :=
      qwf maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' fits tail
theorem qnr {mask goal : Nat} {width fuel remInit count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q1r1 (q192 width) mask)
    (goalMask : q1r1 mask goal)
    (chartOK : ∀ c, chart = some c → q1pf mask goal c)
    (autos : qrb mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q1r1 mask w) (stockNd : stock.Nodup)
    (known : q1rq bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qhk mask goal chart (q8d goal bounds) witnesses
      (q1rl count (q15m mask stock fuel remInit forest) moves links 0)
      stock fuel remInit = true)
    (nodeCheck : q113 0 count (qkq mask goal chart (q8d goal bounds)
      count (q15m mask stock fuel remInit forest) moves links sample tags) = true)
    {k : Nat} {S : Finset Nat} (hk : k ≤ fuel) (sub : ∀ w ∈ S, w ∈ stock)
    (ess : ∀ entry ∈ witnesses, qn3 entry ∈ S)
    (live : LiveWord mask goal k remInit S) : False := by
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token, tokenBound, eq⟩ := qu6 stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := q128 stock fuel remInit token
  have eq' : state.2.2.1.toFinset = S := eq
  have v : qsl mask goal state := ⟨(qao stock token).nodup stockNd, k, hk, by rwa [eq']⟩
  have cutOpen (s : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (h : qsl mask goal s) :
      q8d goal bounds s = false := by
    rw [q21]
    exact q1h known submasks h
  have openRoot := qlx goalMask chartOK v (cutOpen _ v)
  have allowed : qcx witnesses state.2.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact ess entry mem
  have checked := qk9 rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!qcx witnesses state.2.2.1 || q13d mask goal chart (q8d goal bounds) state ||
    q1rl count (q15m mask stock fuel remInit forest) moves links 0 token state) = true at checked
  simp only [allowed, openRoot, Bool.not_true, Bool.false_or] at checked
  have finish := qoa maskBounds goalMask chartOK cutOpen autos nodeCheck
  have still : LiveWord mask goal k remInit state.2.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.2.1, q1r1 mask w := by
    intro w hw
    exact stockMasked _ ((qao stock token).subset hw)
  obtain ⟨i, s, hi, restore, cap, _, plan⟩ := qwf maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k hk plan
theorem ql3 {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q1r1 (q192 width) mask)
    (goalMask : q1r1 mask goal) (proper : qrd mask goal)
    (chartOK : ∀ c, chart = some c → q1pf mask goal c)
    (autos : qrb mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q1r1 mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (qbv mask goal stock) = true)
    (known : q1rq bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qhk mask goal chart (q8d goal bounds) witnesses
      (q1rl count (q15m mask stock fuel 0 forest) moves links 0)
      stock fuel 0 = true)
    (nodeCheck : q113 0 count (qkq mask goal chart (q8d goal bounds)
      count (q15m mask stock fuel 0 forest) moves links sample tags) = true) :
    q1rn 0 mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q7c stockMasked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  exact qnr maskBounds goalMask chartOK autos stockMasked stockNd known submasks rootCheck nodeCheck
    (by omega) sub (fun e he => q2 (List.all_eq_true.mp essential e he) sub live) live
theorem qs6 {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q1r1 (q192 width) mask)
    (goalMask : q1r1 mask goal) (proper : qrd mask goal)
    (chartOK : ∀ c, chart = some c → q1pf mask goal c)
    (autos : qrb mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q1r1 mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (qq9 mask goal stock) = true)
    (mono : q1rn 0 mask stock goal (fuel + 1))
    (known : q1rq bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qhk mask goal chart (q8d goal bounds) witnesses
      (q1rl count (q15m mask stock fuel 1 forest) moves links 0)
      stock fuel 1 = true)
    (nodeCheck : q113 0 count (qkq mask goal chart (q8d goal bounds)
      count (q15m mask stock fuel 1 forest) moves links sample tags) = true) :
    q1rn 1 mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q7c stockMasked build hit proper
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
  · have pf : ¬qsr mask goal := by
      unfold qsr; rw [goalMask]; exact fun h => h.elim proper.1 proper.2
    have sm : mask &&& mask = mask := by simp
    obtain ⟨n, hn, built⟩ := qj7 live mask sm pf
    have starts : ∀ w ∈ qdj mask S, qfo mask stock w := by
      intro w hw
      simp only [qdj, qm6, Finset.mem_insert, Finset.mem_image] at hw
      rcases hw with rfl | rfl | ⟨x, hx, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [stockMasked _ (sub _ hx)]
        exact Or.inr (Or.inr (sub _ hx))
    obtain ⟨ys, len, built', out⟩ := qa4 built starts
    rw [goalMask] at out
    have lo := mono ys built' out
    omega
  · exact qnr maskBounds goalMask chartOK autos stockMasked stockNd known submasks rootCheck nodeCheck
      (by omega) sub (fun e he => q2g (List.all_eq_true.mp essential e he) sub live) live
def qci (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := q1s7 index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo + hi) / 2
        let code := q1s7 data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid + 1) hi
      else none) trials) offset (offset + size)
def qac (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices
theorem qb {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, q1r1 mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)
theorem q1f {ws : List Nat}
    (h : (ws.dedup.length == ws.length) = true) : ws.Nodup :=
  List.nodup_iff_length_dedup_eq.mpr (beq_iff_eq.mp h)
theorem q8n {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => qq6 oldMask old (rename w)) = true) :
    ∀ w ∈ new, qfo oldMask old (rename w) := by
  intro w hw
  exact q8j.mp (List.all_eq_true.mp h w hw)
def qrt {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0
def q1io {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [qrt bank g]
theorem qsk {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp
theorem qut {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]
theorem q1cm {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]
theorem qrk {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (qrt bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [qrt, PEqualNP.CircuitLowerBounds.GateOp.eval, qut, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qsk bank i.val k
  · simp only [qrt, PEqualNP.CircuitLowerBounds.GateOp.eval, q1cm, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qsk bank i.val k
  · simp only [qrt, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, qsk]
theorem qn1 {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl q1io bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (q1io bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [q1io, List.map_append, List.map_cons, List.map_nil,
        qrk bank i g (hfan g List.mem_cons_self).1]
    rw [ih (q1io bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]
theorem q6 {mask w : Nat} {bank : List Nat}
    (av : qfo mask bank w) : qis mask bank w :=
  ⟨w, w, av, av, Or.inl (by simp)⟩
theorem q8t {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op = .and ∨ g.op = .or) (hlen : g.inputs.length ≤ 2) :
    qis (q192 rows) (bank.map BitVec.toNat) (qrt bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  have zeroAv : qfo (q192 rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : qfo (q192 rows) (bank.map BitVec.toNat) (q192 rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact q6 (by simpa [qrt, q192] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact q6 (by simpa [qrt] using qbk bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, qbk bank a, qbk bank b,
            Or.inl (by simp [qrt, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact q6 (by simpa [qrt] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact q6 (by simpa [qrt] using qbk bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, qbk bank a, qbk bank b,
            Or.inr (by simp [qrt, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
theorem qc9 {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate) (hop : g.op = .not) :
    qom (q192 rows) (bank.map BitVec.toNat) (qrt bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  subst hop
  have zeroAv : qfo (q192 rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  cases ins with
  | nil => exact ⟨0, zeroAv, by simpa [qrt] using q1rh (0 : BitVec rows)⟩
  | cons a _ => exact ⟨_, qbk bank a, by simpa [qrt] using q1rh (bank.getD a 0)⟩
theorem qpf {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate) (nb : Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2)
    (hnot : (gs.filter fun g => @decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.not)
      (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb) :
    ∃ vs, vs.length = gs.length ∧ qmf (q192 rows) (bank.map BitVec.toNat) nb vs ∧
      ∀ v ∈ gs.foldl q1io bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  letI : DecidableEq PEqualNP.CircuitLowerBounds.GateOp := PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq
  induction gs generalizing bank nb with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := qrt bank g
    have hg := hfan g List.mem_cons_self
    have hrest : ∀ g' ∈ gs, g'.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g'.inputs.length ≤ 2 := fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')
    have hop := hg.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have eq : (q1io bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [q1io, v]
    have swapSup : ∀ u ∈ bank.map BitVec.toNat ++ [v.toNat],
        qfo (q192 rows) (v.toNat :: bank.map BitVec.toNat) u := by
      intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    rcases hop with hAnd | hOr | hNot
    · have hnot' : (gs.filter fun g' => @decide (g'.op = PEqualNP.CircuitLowerBounds.GateOp.not)
          (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb := by
        simpa [List.filter_cons, hAnd] using hnot
      obtain ⟨xs, len, build, sub⟩ := ih (q1io bank g) nb hrest hnot'
      rw [eq] at build
      have b' : qmf (q192 rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
        qhh swapSup build
      have gm := q8t bank g (Or.inl hAnd) hg.2
      refine ⟨v.toNat :: xs, by simp [len], ?_, ?_⟩
      · cases nb with
        | zero => exact ⟨gm, b'⟩
        | succ nb => exact Or.inl ⟨gm, b'⟩
      · intro u hu; have m := sub u hu; rw [eq] at m
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
    · have hnot' : (gs.filter fun g' => @decide (g'.op = PEqualNP.CircuitLowerBounds.GateOp.not)
          (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb := by
        simpa [List.filter_cons, hOr] using hnot
      obtain ⟨xs, len, build, sub⟩ := ih (q1io bank g) nb hrest hnot'
      rw [eq] at build
      have b' : qmf (q192 rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
        qhh swapSup build
      have gm := q8t bank g (Or.inr hOr) hg.2
      refine ⟨v.toNat :: xs, by simp [len], ?_, ?_⟩
      · cases nb with
        | zero => exact ⟨gm, b'⟩
        | succ nb => exact Or.inl ⟨gm, b'⟩
      · intro u hu; have m := sub u hu; rw [eq] at m
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
    · cases nb with
      | zero =>
        simp [List.filter_cons, hNot] at hnot
      | succ nb =>
        have hnot' : (gs.filter fun g' => @decide (g'.op = PEqualNP.CircuitLowerBounds.GateOp.not)
            (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb := by
          simp only [List.filter_cons, hNot, decide_true, ite_true, List.length_cons] at hnot
          omega
        obtain ⟨xs, len, build, sub⟩ := ih (q1io bank g) nb hrest hnot'
        rw [eq] at build
        have b' : qmf (q192 rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
          qhh swapSup build
        have gn := qc9 bank g hNot
        refine ⟨v.toNat :: xs, by simp [len], Or.inr ⟨gn, b'⟩, ?_⟩
        intro u hu; have m := sub u hu; rw [eq] at m
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
theorem qnp {nb m1 m2 g1 g2 min : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : q1rn nb m1 b1 g1 min) : q1rn nb m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h
theorem qmd {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents A C) :
    (C.gates.foldl q1io raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · simp at hj
    · exact hp
  let u : Fin n := ⟨j / m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  let v : Fin m := ⟨j % m, Nat.mod_lt j hm⟩
  have hjEq : m * u.val + v.val = j := Nat.div_add_mod j m
  have hbank := hRaw u v
  have hfg := hGoal u v
  have hbits := qn1 raw ⟨j, hj⟩ C.gates hfan
  have hevj := hrep u v
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
  rw [hjEq] at hbank hfg
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← qsk]
theorem qgn {n m nb : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    {min budget : Nat}
    (claim : q1rn nb (q192 (n * m)) (raw.map BitVec.toNat) goal.toNat min)
    (hbudget : budget < min) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.NotBracket.notCount C ≤ nb ∧ C.size ≤ budget ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hfan, hnot, hsize, hrep⟩
  obtain ⟨vs, len, built, sub⟩ := qpf raw C.gates nb hfan hnot
  let eb := C.gates.foldl q1io raw
  have same : eb.getD C.output 0 = goal := qmd raw goal A hRaw hGoal C hfan hrep
  have av : qfo (q192 (n * m)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega
theorem qd {nb mask goal min : Nat} {raw stock : List Nat}
    (sub : raw.all (fun w => w == 0 || w == mask || stock.contains w) = true)
    (bound : q1rn nb mask stock goal min) : q1rn nb mask raw goal min := by
  have hs : ∀ w ∈ raw, qfo mask stock w := by
    intro w hw
    have h := List.all_eq_true.mp sub w hw
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with (rfl | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  exact qlj bound hs
end PEqualNP.Outside.V_meta_124688__k13_aux

open PEqualNP.Outside.V_meta_124688__k13_aux
namespace ResearchDeep124689
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev State := Nat × Nat × List Nat × List (Nat × Nat × Nat)
def stock : List Nat := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
def chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[10, 11, 9, 1, 9, 1, 9, 23, 10, 15, 23, 19, 18, 18, 32, 8, 34, 6, 3, 25, 18, 4, 26, 34],rfl⟩
def deep : Nat → State → Bool
  | 0, s => q13d 0xfffffffff 1894317730 chart (fun _ => false) s
  | d+1, s => q13d 0xfffffffff 1894317730 chart (fun _ => false) s ||
      q5f 0xfffffffff 1894317730 chart (fun _ => false) (fun _ child => deep d child)
        s (0,0) (s.2.2.1.map fun _ => (0,0))

theorem goalMasked : q1r1 0xfffffffff 1894317730 := by unfold q1r1; decide +kernel
theorem chartOK : ∀ c, chart = some c → q1pf 0xfffffffff 1894317730 c := qio (by decide +kernel)
theorem deep_sound {d : Nat} {s : State} (ok : deep d s = true)
    (viable : qsl 0xfffffffff 1894317730 s) : False := by
  induction d generalizing s with
  | zero =>
    have opened := qlx (cut := fun _ => false) goalMasked chartOK viable (show (fun _ : State => false) s = false from rfl)
    change q13d 0xfffffffff 1894317730 chart (fun _ => false) s = true at ok
    exact Bool.noConfusion (ok.symm.trans opened)
  | succ d ih =>
    have opened := qlx (cut := fun _ => false) goalMasked chartOK viable (show (fun _ : State => false) s = false from rfl)
    have checked : q5f 0xfffffffff 1894317730 chart (fun _ => false)
        (fun _ child => deep d child) s (0,0) (s.2.2.1.map fun _ => (0,0)) = true := by
      simpa only [deep, opened, Bool.false_or] using ok
    obtain ⟨nd,k,cap,live⟩ := viable
    have scanned := checked
    simp only [q5f, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases qk7 wide (show qsl 0xfffffffff 1894317730 s from ⟨nd,k,cap,live⟩) with ⟨hr0,hit⟩ | ⟨child,possible,cv⟩
    · have hmem : s.2.2.1.contains 1894317730 = true := List.contains_iff_mem.mpr hit
      change (s.2.1 != 0 || !s.2.2.1.contains 1894317730) = true at absent
      rw [hr0,hmem] at absent
      simp at absent
    · obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
      have r := qs2 checked ha legal eval goalMasked cv nd
        (qlx (cut := fun _ => false) goalMasked chartOK cv (show (fun _ : State => false) child = false from rfl))
      exact ih r cv

def monowits := qam stock [537,265753,530432,796185,1062916,1326080,1579024,1835520,2104336,2363910,2626566,2886144]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mono11 : q1rn 0 0xfffffffff stock 1894317730 11 := by
  apply q8 (witnesses := monowits)
  · unfold qrd; decide +kernel
  · exact qb (by decide +kernel)
  · decide +kernel
  · decide +kernel
def root11 (token : Nat) : Bool := deep 4 (q128 stock 10 1 token)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_0 : q113 0 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_1 : q113 64 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_2 : q113 128 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_3 : q113 192 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_4 : q113 256 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_5 : q113 320 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_6 : q113 384 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_7 : q113 448 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_8 : q113 512 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_9 : q113 576 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_10 : q113 640 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_11 : q113 704 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_12 : q113 768 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_13 : q113 832 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_14 : q113 896 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_15 : q113 960 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_16 : q113 1024 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_17 : q113 1088 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_18 : q113 1152 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_19 : q113 1216 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_20 : q113 1280 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_21 : q113 1344 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_22 : q113 1408 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_23 : q113 1472 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_24 : q113 1536 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_25 : q113 1600 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_26 : q113 1664 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_27 : q113 1728 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_28 : q113 1792 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_29 : q113 1856 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_30 : q113 1920 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_31 : q113 1984 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_32 : q113 2048 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_33 : q113 2112 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_34 : q113 2176 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_35 : q113 2240 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_36 : q113 2304 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_37 : q113 2368 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_38 : q113 2432 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_39 : q113 2496 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_40 : q113 2560 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_41 : q113 2624 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_42 : q113 2688 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_43 : q113 2752 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_44 : q113 2816 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_45 : q113 2880 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_46 : q113 2944 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_47 : q113 3008 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_48 : q113 3072 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_49 : q113 3136 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_50 : q113 3200 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_51 : q113 3264 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_52 : q113 3328 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_53 : q113 3392 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_54 : q113 3456 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_55 : q113 3520 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_56 : q113 3584 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_57 : q113 3648 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_58 : q113 3712 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_59 : q113 3776 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_60 : q113 3840 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_61 : q113 3904 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_62 : q113 3968 64 root11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11_63 : q113 4032 64 root11 = true := by decide +kernel
theorem allRoots11 : q113 0 4096 root11 = true := (@qa6 0 2048 2048 root11 (@qa6 0 1024 1024 root11 (@qa6 0 512 512 root11 (@qa6 0 256 256 root11 (@qa6 0 128 128 root11 (@qa6 0 64 64 root11 block11_0 block11_1) (@qa6 128 64 64 root11 block11_2 block11_3)) (@qa6 256 128 128 root11 (@qa6 256 64 64 root11 block11_4 block11_5) (@qa6 384 64 64 root11 block11_6 block11_7))) (@qa6 512 256 256 root11 (@qa6 512 128 128 root11 (@qa6 512 64 64 root11 block11_8 block11_9) (@qa6 640 64 64 root11 block11_10 block11_11)) (@qa6 768 128 128 root11 (@qa6 768 64 64 root11 block11_12 block11_13) (@qa6 896 64 64 root11 block11_14 block11_15)))) (@qa6 1024 512 512 root11 (@qa6 1024 256 256 root11 (@qa6 1024 128 128 root11 (@qa6 1024 64 64 root11 block11_16 block11_17) (@qa6 1152 64 64 root11 block11_18 block11_19)) (@qa6 1280 128 128 root11 (@qa6 1280 64 64 root11 block11_20 block11_21) (@qa6 1408 64 64 root11 block11_22 block11_23))) (@qa6 1536 256 256 root11 (@qa6 1536 128 128 root11 (@qa6 1536 64 64 root11 block11_24 block11_25) (@qa6 1664 64 64 root11 block11_26 block11_27)) (@qa6 1792 128 128 root11 (@qa6 1792 64 64 root11 block11_28 block11_29) (@qa6 1920 64 64 root11 block11_30 block11_31))))) (@qa6 2048 1024 1024 root11 (@qa6 2048 512 512 root11 (@qa6 2048 256 256 root11 (@qa6 2048 128 128 root11 (@qa6 2048 64 64 root11 block11_32 block11_33) (@qa6 2176 64 64 root11 block11_34 block11_35)) (@qa6 2304 128 128 root11 (@qa6 2304 64 64 root11 block11_36 block11_37) (@qa6 2432 64 64 root11 block11_38 block11_39))) (@qa6 2560 256 256 root11 (@qa6 2560 128 128 root11 (@qa6 2560 64 64 root11 block11_40 block11_41) (@qa6 2688 64 64 root11 block11_42 block11_43)) (@qa6 2816 128 128 root11 (@qa6 2816 64 64 root11 block11_44 block11_45) (@qa6 2944 64 64 root11 block11_46 block11_47)))) (@qa6 3072 512 512 root11 (@qa6 3072 256 256 root11 (@qa6 3072 128 128 root11 (@qa6 3072 64 64 root11 block11_48 block11_49) (@qa6 3200 64 64 root11 block11_50 block11_51)) (@qa6 3328 128 128 root11 (@qa6 3328 64 64 root11 block11_52 block11_53) (@qa6 3456 64 64 root11 block11_54 block11_55))) (@qa6 3584 256 256 root11 (@qa6 3584 128 128 root11 (@qa6 3584 64 64 root11 block11_56 block11_57) (@qa6 3712 64 64 root11 block11_58 block11_59)) (@qa6 3840 128 128 root11 (@qa6 3840 64 64 root11 block11_60 block11_61) (@qa6 3968 64 64 root11 block11_62 block11_63))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem oneNot11 : q1rn 1 0xfffffffff stock 1894317730 11 := by
  intro values build hit
  by_contra! small
  have stockMasked : ∀ w ∈ stock, q1r1 0xfffffffff w := qb (by decide +kernel)
  have proper : qrd 0xfffffffff 1894317730 := by unfold qrd; decide +kernel
  obtain ⟨k,t,S,hk,ht,live,sub⟩ := q7c stockMasked build hit proper
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
  · have pf : ¬qsr 0xfffffffff 1894317730 := by
      unfold qsr; rw [goalMasked]; exact fun h => h.elim proper.1 proper.2
    obtain ⟨n,budget,built⟩ := qj7 live 0xfffffffff (by simp) pf
    have starts : ∀ w ∈ qdj 0xfffffffff S, qfo 0xfffffffff stock w := by
      intro w hw
      simp only [qdj, qm6, Finset.mem_insert, Finset.mem_image] at hw
      rcases hw with rfl | rfl | ⟨x,hx,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [stockMasked _ (sub _ hx)]
        exact Or.inr (Or.inr (sub _ hx))
    obtain ⟨ys,len,built',out⟩ := qa4 built starts
    rw [goalMasked] at out
    have lower := mono11 ys built' out
    omega
  · have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
    obtain ⟨token,tokenBound,eq⟩ := qu6 stock S
    rw [Finset.inter_eq_right.mpr included] at eq
    let state := q128 stock 10 1 token
    have eq' : state.2.2.1.toFinset = S := eq
    have viable : qsl 0xfffffffff 1894317730 state :=
      ⟨(qao stock token).nodup (by decide +kernel),k,by change k ≤ 10; omega,by rwa [eq']⟩
    have checked := qk9 allRoots11 (Nat.zero_le token) (by change token < 4096 at tokenBound; exact tokenBound)
    exact deep_sound checked viable
end ResearchDeep124689
namespace PEqualNP.Outside.Research124689
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 3]⟩,
⟨.or, [12, 2]⟩,
⟨.or, [12, 4]⟩,
⟨.or, [7, 9]⟩,
⟨.or, [10, 11]⟩,
⟨.or, [7, 11]⟩,
⟨.or, [2, 5]⟩,
⟨.and, [13, 15]⟩,
⟨.and, [14, 16]⟩,
⟨.and, [0, 17]⟩,
⟨.and, [18, 6]⟩,
⟨.and, [2, 8]⟩,
⟨.or, [19, 20]⟩,
⟨.or, [24, 21]⟩,
⟨.or, [25, 22]⟩,
⟨.or, [26, 23]⟩], 27⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : ∃ C : Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1894317730 (6*i.val+j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, by decide, ?_⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have h : ∀ j : Fin witness.gates.length,
        ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witness j.val).inputs, i < 12 + j.val := by decide
    intro j hj
    exact h ⟨j,hj⟩
  · decide +kernel
end PEqualNP.Outside.Research124689
open PEqualNP.Outside.V_meta_124688__k13_aux
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower124689 (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hnot : PEqualNP.NotBracket.notCount C ≤ 1)
    (hrep : PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1894317730 (6*i.val+j.val)) C) :
    11 ≤ C.size := by
  by_contra h
  have hle : C.size ≤ 10 := by omega
  let raw : List (BitVec 36) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
  let target : BitVec 36 := 1894317730
  have claim : q1rn 1 (q192 36) (raw.map BitVec.toNat) target.toNat 11 := ResearchDeep124689.oneNot11
  exact qgn raw target _ (by decide +kernel) (by decide +kernel) claim (by decide)
    ⟨C, hfan, hnot, hle, hrep⟩
