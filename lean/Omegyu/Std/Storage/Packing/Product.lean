import Omegyu.Std.Storage.Packing.Fields

/-!
# Record layout

Members consume the cursor in declaration order. An enclosing product can
start anywhere in a word. Each component inherits the cursor from the
preceding component, including when it is itself a record or a choice.
-/

namespace Omegyu.Std.Packing.Fields

variable {V : Ty → Type} {ts : List Ty} {c : Context}

def stop : {ts : List Ty} → Fields ts → Nat → Nat
  | _, .nil, p => p
  | _, .cons f rest, p => rest.stop (f.stop p)

theorem advance (fs : Fields ts) (p : Nat) : p ≤ fs.stop p := by
  induction fs generalizing p with
  | nil => exact Nat.le_refl _
  | cons f rest ih => exact Nat.le_trans (f.advance p) (ih (f.stop p))

def put : {ts : List Ty} → Fields ts → Nat → Values ts → Words → Words
  | _, .nil, _, _, w => w
  | _, .cons f rest, p, (x, xs), w => rest.put (f.stop p) xs (f.put p x w)

def read : {ts : List Ty} → (fs : Fields ts) → Nat → Words → Values fs.sides → Values ts
  | _, .nil, _, _, _ => ()
  | _, .cons f rest, p, w, a => (f.read p w a.1, rest.read (f.stop p) w a.2)

def replace : {ts : List Ty} → Fields ts → Nat → View V ts → Inputs V → Inputs V
  | _, .nil, _, _, es => es
  | _, .cons f rest, p, v, es =>
    rest.replace (f.stop p) (View.tail v) (f.replace p (v .here) es)

def extract (names : List String) : {ts : List Ty} → (fs : Fields ts) → Nat → Inputs V →
    View V fs.sides → Expr V (.tuple ts names)
  | _, .nil, _, _, _ => .const ()
  | _, .cons f rest, p, es, v =>
    .cons (f.extract p es (v .here)) (rest.extract [] (f.stop p) es (View.tail v))

theorem frame (fs : Fields ts) (p : Nat) (xs : Values ts) (w : Words) :
    Frame (fs.put p xs w) w p (fs.stop p) := by
  induction fs generalizing p w with
  | nil => exact fun _ _ => rfl
  | cons f rest ih =>
    exact (f.frame p xs.1 w).thenWrite (ih (f.stop p) xs.2 _) (f.advance p) (rest.advance _)

theorem congr (fs : Fields ts) {p : Nat} {w z : Words} (h : Agree w z p (fs.stop p))
    (a : Values fs.sides) : fs.read p w a = fs.read p z a := by
  induction fs generalizing p with
  | nil => rfl
  | cons f rest ih =>
    exact Prod.ext (f.congr (h.restrict (Nat.le_refl _) (rest.advance _)) _)
      (ih (h.restrict (f.advance p) (Nat.le_refl _)) _)

theorem read_put (fs : Fields ts) (p : Nat) (xs : Values ts) (fits : fs.Fits xs) (w : Words) :
    fs.read p (fs.put p xs w) (fs.save xs) = xs := by
  induction fs generalizing p w with
  | nil => rfl
  | cons f rest ih =>
    exact Prod.ext ((f.congr (rest.frame (f.stop p) xs.2 (f.put p xs.1 w)).before _).trans
      (f.read_put p xs.1 fits.1 w)) (ih (f.stop p) xs.2 fits.2 _)

theorem replace_eval (fs : Fields ts) {xs : Values ts} {v : View Ty.denote ts}
    {es : Inputs Ty.denote} {w : Words} (fits : fs.Fits xs) (values : View.Holds c v xs)
    (words : Represents c es w) (p : Nat) :
    Represents c (fs.replace p v es) (fs.put p xs w) := by
  induction fs generalizing es w p with
  | nil => exact words
  | cons f rest ih =>
    exact ih fits.2 values.tail (f.replace_eval fits.1 (values .here) words p) (f.stop p)

theorem extract_eval (fs : Fields ts) (names : List String)
    {v : View Ty.denote fs.sides} {a : Values fs.sides}
    {es : Inputs Ty.denote} {w : Words} (values : View.Holds c v a)
    (words : Represents c es w) (p : Nat) :
    (fs.extract names p es v).eval c = .ok (fs.read p w a) := by
  induction fs generalizing p names with
  | nil => rfl
  | cons f rest ih =>
    exact View.bind_eval (f.extract_eval (values .here) words p)
      (ih [] values.tail (f.stop p))

def tuple (fs : Fields ts) (names : List String := []) : Format (.tuple ts names) where
  stop := fs.stop
  advance := fs.advance
  side := .tuple fs.sides
  Fits := fs.Fits
  check := if h : fs.unconditional then .all (fs.total h) else
    .test (fun e => fs.test (View.project e)) (fun h => fs.test_eval (View.project_eval h))
  put := fs.put
  save := fs.save
  read := fs.read
  replace p e := fs.replace p (View.project e)
  keep e := fs.keep (View.project e)
  extract p es e := fs.extract names p es (View.project e)
  frame := fs.frame
  congr := fs.congr
  read_put := fs.read_put
  replace_eval fits he := fs.replace_eval fits (View.project_eval he)
  keep_eval fits he := fs.keep_eval (View.project_eval he) fits
  extract_eval he := fs.extract_eval names (View.project_eval he)

end Omegyu.Std.Packing.Fields
