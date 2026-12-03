/-
Compare `A402341.aComp` (proved equal to the literal definition `A402341.a`, see
`aComp_eq`) with every line of the OEIS b-file, and check that the central coefficient
is the largest coefficient of the row.

Usage:  lake env lean --run OeisProofs/A402341/CheckBFile.lean <path to b402341.txt>

This is a computation run by the Lean interpreter, not a kernel-checked proof.
The rows are produced one after the other with `A402341.rowNext`; by definition
`row (n + 1) = rowNext (row n)` and `aComp n = (row n).getD (15 * n / 2) 0`.
-/
import OeisProofs.A402341.DataCheck

open A402341

/-- Split a line into whitespace-separated tokens. -/
def tokens (s : String) : List String :=
  let step := fun (st : List String × List Char) (c : Char) =>
    if c == ' ' || c == '\t' || c == '\r' || c == '\n' then
      (if st.2.isEmpty then st.1 else st.1 ++ [String.ofList st.2], [])
    else (st.1, st.2 ++ [c])
  let st := s.toList.foldl step ([], [])
  if st.2.isEmpty then st.1 else st.1 ++ [String.ofList st.2]

def main (args : List String) : IO UInt32 := do
  let path := args.head!
  let lines ← IO.FS.lines path
  let mut checked : Nat := 0
  let mut bad : Nat := 0
  let mut notLargest : Nat := 0
  let mut expected : Nat := 0
  let mut r : List Nat := row 0
  for raw in lines do
    let toks := tokens raw
    match toks with
    | [] => continue
    | t :: _ =>
      if t.toList.head? == some '#' then
        continue
    match toks with
    | [xs, ys] =>
      match xs.toNat?, ys.toNat? with
      | some n, some v =>
        if n != expected then
          bad := bad + 1
          IO.println s!"unexpected index {n} (expected {expected})"
        else
          let c := r.getD (15 * n / 2) 0
          if c != v then
            bad := bad + 1
            IO.println s!"MISMATCH at n = {n}"
          if r.foldl max 0 != c then
            notLargest := notLargest + 1
            IO.println s!"central coefficient is not the largest at n = {n}"
          checked := checked + 1
          r := rowNext r
          expected := n + 1
      | _, _ =>
        bad := bad + 1
        IO.println s!"unparsed line: {raw}"
    | _ =>
      bad := bad + 1
      IO.println s!"unparsed line: {raw}"
  IO.println s!"terms compared = {checked} (n = 0 .. {expected - 1}), mismatches = {bad}, rows whose central coefficient is not the largest = {notLargest}"
  return (if bad == 0 && notLargest == 0 then 0 else 1)
