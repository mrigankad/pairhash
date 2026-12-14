import PairhashProof.Model

/-!
Runs the model on the test vectors: `lake env lean --run Vectors.lean ../tests/vectors.txt`
-/

open Pairhash

def splitmix (seed : UInt64) (n : ℕ) : Array ℕ := Id.run do
  let mut state := seed
  let mut out := #[]
  for _ in [0:n] do
    state := state + 0x9e3779b97f4a7c15
    let mut z := state
    z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
    z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
    out := out.push (z ^^^ (z >>> 31)).toNat
  return out

def wide (r : Array ℕ) (i : ℕ) : ℕ := r[i]! * 2 ^ 64 + r[i + 1]!

def word (x : ℕ) : Fin N := ⟨x % N, Nat.mod_lt _ (by unfold N; norm_num)⟩

def point (x : ℕ) : Fin (2 ^ 126) := ⟨x / 4 % 2 ^ 126, Nat.mod_lt _ (by norm_num)⟩

def main (args : List String) : IO UInt32 := do
  let t := splitmix 0x243f6a8885a308d3 260
  let data := (splitmix 99 1000).toList.flatMap fun x => (List.range 8).map fun i => x / 256 ^ i % 256
  let mut good := 0
  let mut bad := 0
  for line in ← IO.FS.lines args.head! do
    if line.startsWith "#" || line.isEmpty then continue
    let parts := ((line.splitOn " ").filter (· ≠ "")).toArray
    let f := splitmix (UInt64.ofNat parts[0]!.toNat!) 6
    let secret : Secret := ((fun i => word t[i.val]!, fun i => word t[128 + i.val]!),
      (point (wide t 256), point (wide t 258)), (wide f 0 : ℕ), (wide f 2 : ℕ), (wide f 4 : ℕ))
    let mut calls := #[]
    for p in parts[1:parts.size - 1] do
      let a := ((p.drop 1).toString.splitOn "*").toArray
      let x := a[0]!.toNat!
      let call := match p.front with
        | 'u' => Call.int x
        | 'w' => Call.wide (x % N) (x / N)
        | 'b' => Call.bytes (data.take x)
        | _ => Call.bytes (List.replicate x 0)
      for _ in [0:(a[1]?.map String.toNat!).getD 1] do calls := calls.push call
    let h := (hash secret calls.toList).val
    let hex := String.ofList (Nat.toDigits 16 h)
    let hex := String.ofList (List.replicate (16 - hex.length) '0') ++ hex
    if hex == parts[parts.size - 1]!.trimAscii.toString then good := good + 1
    else
      bad := bad + 1
      IO.println s!"{line.take 60}: got {hex}"
  IO.println s!"{good} hashes match, {bad} do not"
  return if bad == 0 && good == 161 then 0 else 1
