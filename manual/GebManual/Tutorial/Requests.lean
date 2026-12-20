/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import VersoManual
public import GebManual.Geb

/-! # Programs that make requests

The tutorial's chapter on programs that read and write files: the step of a program, the
datatypes of the host's protocol, and the command that runs it.
-/

open Verso.Genre Manual
open GebManual.Geb

#doc (Manual) "Programs that make requests" =>
%%%
tag := "tutorial-requests"
%%%

A function from trees to trees, run by `geb-author run`, reads one file and writes one. A
program that reads or writes several files, or decides what to read from what it has read, is
written as a step instead: a function from trees to trees that the host applies to an event and
whose result is an action. The host performs the action's request, a read or a write of a file,
and applies the step again to the state the action carried and the request's result, until an
action ends the run with an exit status. The program is thus a state machine, and every effect
is a request that the host performs, so that the step remains a total function of the kernel
({ref "files-editions"}[Files, editions and the host boundary]).

The datatypes of the protocol are those of the library's module `Requests`:

* an `Event` is `(start VERSION & ARGUMENTS)`, the start with the protocol's version and the
  arguments given to the host as byte strings, or `(resume STATE RESULT)`;
* an `Action` is `(done STATUS)` or `(call REQUEST STATE)`;
* a `Request` is `(read PATH)` or `(write PATH BYTES)`;
* a `Result` is `(failed FAILURE)` or `(succeeded & VALUES)`, a read succeeding with the file's
  bytes, which `contents` gives.

# A program that reads and writes

The tour's entry `Shout.step` takes two paths, reads the first file and writes its bytes in
upper case to the second, using `Upper.upper` of the first program, which the tour lists as its
source `first/Upper.geb`.

{gebListing "examples/tutorial/tour.manifest" "Shout.geb"}

`step` decodes the event, and dispatches on its constructor: at the start it checks the
protocol's version and calls `begin` with the arguments, which requests the read of the first
path and keeps the second, the output's, in the state `(reading out)`; on resumption it decodes
the state and calls `after`, which requests the write once the read has succeeded and ends the
run once the write has. The state is a datatype of the program's own, whose tree the host keeps
between steps without reading it. The examples of the note run the three steps of a successful
run on trees written by hand.

```
printf 'Hello, world\n' > hello.txt
geb/bin/geb-author interact tour.manifest Shout.step hello.txt shouted.txt
echo $?
cat shouted.txt
```

`interact MANIFEST NAME ARGUMENT…` compiles the program and runs the entry `NAME` as a step,
with the arguments after its name, resolving relative paths against the working directory. Its
exit status is the program's. A read of a missing file fails with `notFound`, so that

```
geb/bin/geb-author interact tour.manifest Shout.step missing.txt out.txt
```

exits with status 1 and writes nothing. The client template's `Copy.geb` and `Settings.geb`
carry the same pattern further: a read whose result names another file to read, and a datatype
saved to a file in the envelope of the library's module `Saved`, with the migration of a value
saved by an earlier revision ({ref "tutorial-keeping"}[Keeping a development]).

# Exercises

1. Change `after` so that a read of a missing input writes the line `missing` to the output, as
   the client template's `Copy.after` does.
2. Take a third argument, and write the input to both the second and the third paths, with a
   state that holds the paths still to write.
