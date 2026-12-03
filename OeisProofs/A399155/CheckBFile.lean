/-
Compare `A399155.a` with every line of an OEIS b-file.

Usage:  lake env lean --run OeisProofs/A399155/CheckBFile.lean <path to b399155.txt>

This is a computation run by the Lean interpreter, not a kernel-checked proof.
-/
import OeisProofs.A399155.Basic

open A399155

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
  let mut first : Option Nat := none
  let mut last : Nat := 0
  for raw in lines do
    let toks := tokens raw
    match toks with
    | [] => continue
    | t :: _ =>
      if t.toList.head? == some '#' then
        continue
    match toks with
    | [x, y] =>
      match x.toNat?, y.toInt? with
      | some n, some v =>
        if first.isNone then
          first := some n
        else if n != last + 1 then
          bad := bad + 1
          IO.println s!"index gap before n = {n}"
        last := n
        if a n != v then
          bad := bad + 1
          IO.println s!"MISMATCH at n = {n}: Lean {a n}, b-file {v}"
        checked := checked + 1
      | _, _ =>
        bad := bad + 1
        IO.println s!"unparsed line: {raw}"
    | _ =>
      bad := bad + 1
      IO.println s!"unparsed line: {raw}"
  IO.println s!"first n = {first.getD 0}, last n = {last}, terms compared = {checked}, problems = {bad}"
  return (if bad == 0 then 0 else 1)
