import Lake
open Lake DSL

package «pythagoras-lean» where
  -- add package configuration options here

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «PythagorasLean» where
  -- add library configuration options here
