# noted

A small daemon in nine files, with one deliberate mismatch per family. The compiler has no complaints: each mistake is
in what one file assumes about another. `MISMATCH` comments mark them, and a correct use of the same function is
usually close by.

```
fracture scan examples/noted
```

`expected.txt` lists the findings. `tests/example.rs` checks that a scan reports these and nothing else.

Do not run it as a real service.
