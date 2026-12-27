# Benchmarks

How Fracture does on old releases of real C projects with a known vulnerability (CVE). `bench/run` scans the last vulnerable and the first fixed release, without focus, extra models or hints. `bench/*.toml` lists the releases with their checksums, and for each CVE the functions that a correct Finding must name.

A CVE counts as found if a Finding of the right Family names a function that relies on the broken rule and one that breaks it. For the blind sets each such match was also read against the source, and dropped if it was about something else. "Strong" means a confidence of 0.7 or more.

## Blind sets

Projects that Fracture was not tuned on. Each set was scanned once, with an engine frozen before (tags `freeze-1` to `freeze-4`). The first set was picked from well-known flaws. The other three came from the National Vulnerability Database by a procedure that was fixed before looking at any candidate. Whether Fracture was likely to find a flaw was never a criterion.

**Found: 10 of 38.**

### Set 1: 1 of 6

| CVE | Project | Family | Result |
| --- | --- | --- | --- |
| CVE-2014-0092 | GnuTLS 3.2.11 | return-domain | found at place 427, confidence 0.41; gone once fixed |
| CVE-2025-31115 | xz 5.8.0 | shared-state | missed |
| CVE-2017-14493 | dnsmasq 2.77 | trust-boundary | missed: the engine crashed |
| CVE-2016-4450 | nginx 1.10.0 | nullness | missed |
| CVE-2018-16840 | curl 7.61.1 | lifetime | missed: the match was about something else |
| CVE-2006-0058 | sendmail 8.13.5 | signal-context | missed |

The crash was fixed afterwards, and the dnsmasq flaw is reported since. The score is from before the fix.

### Set 2: 0 of 8

| CVE | Project | Family | What was missing |
| --- | --- | --- | --- |
| CVE-2020-9274 | pure-ftpd 1.0.49 | object-state | a field of a new object that is never set and read later by others |
| CVE-2019-13117 | libxslt 1.1.33 | object-state | the same, for one branch that sets one field of two |
| CVE-2021-32686 | PJSIP 2.11 | shared-state | no access holds the right lock, so none can be inferred |
| CVE-2019-12107 | MiniUPnPd 2.1 | return-domain | `snprintf` returns the length it wanted, not what it wrote |
| CVE-2023-40303 | inetutils 2.4 | return-domain | a result that nobody looks at was not reported |
| CVE-2025-8837 | jasper 4.2.7 | lifetime | a pointer in a longer-lived object is freed and left there |
| CVE-2023-37185 | c-blosc2 2.9.2 | nullness | a field copied through several structs may be NULL |
| CVE-2025-15534 | raylib 5.5 | trust-boundary | the right allocation, but at 0.54, without its source, and still reported once fixed |

### Set 3: 3 of 12

| CVE | Project | Family | Result |
| --- | --- | --- | --- |
| CVE-2022-0699 | shapelib 1.5.0 | lifetime | found at place 1, 0.95; gone once fixed |
| CVE-2015-1379 | socat 1.7.2.4 | signal-context | found at place 1, 1.00; still reported once fixed, because the new guard is not recognised |
| CVE-2019-3817 | libcomps 0.1.9 | lifetime | found at place 35, 0.66; gone once fixed |
| CVE-2025-34450 | rtl_433 25.02 | trust-boundary | missed: a write position that moves on with the input and is never compared with the array's size |
| CVE-2022-29788 | libmobi 0.10 | nullness | missed: `count - 1` as a bound while `count` may be 0 |
| CVE-2026-41254 | lcms2 2.18 | trust-boundary | missed: the overflow check comes after the multiplication |
| CVE-2019-17533 | matio 1.5.17 | object-state | missed: bytes from a file used as a string that nothing ends |
| CVE-2026-57486 | libupnp 2.0.1 | nullness | missed: fields that are NULL in a new object, passed to `strcmp` |
| CVE-2020-28896 | neomutt 20200925 | return-domain | missed: the result of a call is ignored |
| CVE-2022-0485 | libnbd 1.10.3 | return-domain | missed: a callback never looks at the error it is given |
| CVE-2021-33796 | mujs 1.1.1 | lifetime | missed: a pointer is lent without a copy, and its owner is freed |
| CVE-2023-30571 | libarchive 3.8.9 | shared-state | missed: `umask` changes the whole process for a moment |

### Set 4: 6 of 12

| CVE | Project | Family | Result |
| --- | --- | --- | --- |
| CVE-2004-2259 | vsftpd 1.2.1 | signal-context | found at place 1, 1.00; still reported once fixed, because the fix changed the interrupted code and not the handler |
| CVE-2002-1563 | stunnel 4.03 | signal-context | found at place 2, 1.00; gone once fixed |
| CVE-2024-3935 | mosquitto 2.0.18 | lifetime | found at place 2, 0.89; gone once fixed |
| CVE-2019-11366 | atftp 0.7.1 | shared-state | found at place 7, 0.82; gone once fixed |
| CVE-2024-8006 | libpcap 1.10.4 | nullness | found at place 9, 0.85; gone once fixed |
| CVE-2020-14396 | LibVNCServer 0.9.12 | nullness | found at place 105, 0.64; the fixed release has another Finding in the same functions |
| CVE-2025-13654 | duc 1.4.5 | trust-boundary | not counted: the right copy, for the wrong reasons |
| CVE-2022-1934 | mruby 3.1.0 | lifetime | not counted: about another pointer |
| CVE-2021-36386 | fetchmail 6.4.19 | object-state | missed: a `va_list` used twice |
| CVE-2022-30783 | ntfs-3g 2021.8.22 | return-domain | missed: 0 returned for "nothing was done" where other results are descriptors |
| CVE-2020-13113 | libexif 0.6.21 | object-state | missed: a field left unset on one path |
| CVE-2020-12105 | openconnect 8.08 | return-domain | missed: a library function with three results, tested as if it had two |

The engine of `freeze-3` finds the same six in this set.

## Precision

From each set, 30 strong Findings were drawn at random. Claude judged each one by reading the source.

| Set | Real | Harmless in practice | Unclear | False |
| --- | --- | --- | --- | --- |
| 1 | 5 | 3 | 8 | 14 |
| 2 | 10 | 5 | 5 | 10 |
| 3 | 1 | 3 | 2 | 24 |
| 4 | 11 | 3 | 0 | 16 |
| Tuned projects | 10 | 6 | 1 | 13 |

- "Real" means that the mistake exists and that some path leads to it, however rare. Many need a failing allocation.
- Set 4 was drawn with at most four Findings from one project.
- In set 3, four causes made 19 of the 24 false alarms.
- In set 4, one of the 11 cannot happen in the configuration that was analysed. By Family, real of all: trust-boundary 1 of 8, lifetime 3 of 6, return-domain 2 of 6, signal-context 2 of 3, object-state 1 of 3, shared-state 1 of 2, nullness 1 of 2.

## Tuned projects

The first nine CVEs, which Fracture was developed on, and the first three blind sets after they had been scanned blind. Engine: `freeze-4`.

**Reported: 21 of 35**, 10 in the overall top five, 15 in the top twenty. In the top ten and gone in the fixed release: 8.

| CVE | Release | Family | Place | Conf. | Fixed release | Findings | Strong |
| --- | --- | --- | --- | --- | --- | --- | --- |
| CVE-2024-6387 | openssh-9.7p1 | signal-context | 5 | 0.87 | gone | 193 | 8 |
| CVE-2025-26465 | openssh-9.9p1 | return-domain | 4 | 0.90 | gone | 244 | 7 |
| CVE-2023-25136 | openssh-9.1p1 | lifetime | 53 | 0.57 | gone | 212 | 13 |
| CVE-2008-5077 | openssl-0.9.8i | return-domain | 11 | 0.85 | gone | 1362 | 42 |
| CVE-2014-0160 | openssl-1.0.1f | trust-boundary | 2 | 0.88 | gone | 1844 | 37 |
| CVE-2021-4034 | polkit-0.120 | trust-boundary | 1 | 0.75 | gone | 3 | 2 |
| CVE-2019-6471 | bind-9.11.7 | shared-state | 1 | 0.96 | #18 (0.85) | 2872 | 92 |
| CVE-2014-0224 | openssl-1.0.1g | object-state | MISSED | - | - | 1832 | 35 |
| CVE-2018-10933 | libssh-0.8.3 | object-state | MISSED | - | - | 115 | 11 |
| CVE-2025-31115 | xz-5.8.0 | shared-state | MISSED | - | - | 243 | 1 |
| CVE-2014-0092 | gnutls-3.2.11 | return-domain | 114 | 0.64 | gone | 987 | 54 |
| CVE-2017-14493 | dnsmasq-2.77 | trust-boundary | 3 | 0.92 | #11 (0.78) | 169 | 26 |
| CVE-2016-4450 | nginx-1.10.0 | nullness | 11 | 0.81 | #72 (0.49) | 330 | 18 |
| CVE-2018-16840 | curl-7.61.1 | lifetime | 96 | 0.51 | gone | 182 | 23 |
| CVE-2006-0058 | sendmail.8.13.5 | signal-context | 17 | 0.81 | gone | 416 | 34 |
| CVE-2020-9274 | pure-ftpd-1.0.49 | object-state | 1 | 0.95 | gone | 54 | 12 |
| CVE-2019-13117 | libxslt-1.1.33 | object-state | MISSED | - | - | 66 | 13 |
| CVE-2021-32686 | pjproject-2.11 | shared-state | MISSED | - | - | 706 | 27 |
| CVE-2019-12107 | miniupnpd-2.1.20180706 | return-domain | 3 | 0.77 | gone | 52 | 7 |
| CVE-2023-40303 | inetutils-2.4 | return-domain | 55 | 0.81 | gone | 500 | 124 |
| CVE-2025-8837 | jasper-4.2.7 | lifetime | MISSED | - | - | 175 | 5 |
| CVE-2023-37185 | c-blosc2-2.9.2 | nullness | MISSED | - | - | 850 | 49 |
| CVE-2025-15534 | raylib-5.5 | trust-boundary | MISSED | - | - | 1114 | 94 |
| CVE-2015-1379 | socat_1.7.2.4.orig | signal-context | 1 | 1.00 | #38 (0.60) | 121 | 18 |
| CVE-2019-17533 | matio-1.5.17 | object-state | 24 | 0.74 | gone | 628 | 27 |
| CVE-2023-30571 | libarchive-3.8.9 | shared-state | MISSED | - | - | 419 | 44 |
| CVE-2022-0485 | libnbd-1.10.3 | return-domain | MISSED | - | - | 61 | 4 |
| CVE-2022-0699 | shapelib-1.5.0 | lifetime | 1 | 0.95 | gone | 307 | 42 |
| CVE-2026-57486 | libupnp-2.0.1 | nullness | MISSED | - | - | 177 | 13 |
| CVE-2026-41254 | lcms2-2.18 | trust-boundary | MISSED | - | - | 251 | 1 |
| CVE-2020-28896 | neomutt-20200925 | return-domain | 39 | 0.77 | gone | 725 | 46 |
| CVE-2021-33796 | mujs-1.1.1 | lifetime | MISSED | - | - | 407 | 2 |
| CVE-2022-29788 | libmobi-0.10 | nullness | MISSED | - | - | 181 | 22 |
| CVE-2025-34450 | rtl_433-25.02 | trust-boundary | 6 | 0.80 | gone | 153 | 17 |
| CVE-2019-3817 | libcomps-0.1.9 | lifetime | 15 | 0.66 | #20 (0.66) | 470 | 9 |

CVE-2022-0485 is listed as missed because the Finding on the right callback names another caller than expected. A Finding that remains in a fixed release may be another one, true or false, in the same functions. For CVE-2019-6471 it is about another field; the Finding on the flaw itself is gone.

## Speed

User time of one scan with all Families from saved FIR, two runs each.

| Release | Seconds |
| --- | --- |
| neomutt 20200925 | 118, 121 |
| BIND 9.11.7 (two libraries) | 90, 106 |
| OpenSSL 1.0.1f (`ssl` and `crypto`) | 60, 69 |
| raylib 5.5 | 19, 19 |
| OpenSSH 9.1p1 | 17, 16 |
| libssh 0.8.3 | 4, 4 |
| pure-ftpd 1.0.49 | 2, 2 |

Lifetime takes more than half of the time on the three largest. The frontend's work is cached: for the 236 files of OpenSSH it takes 9 seconds the first time and 0.15 when nothing changed. Two large Families running side by side need more memory, which `--jobs 1` avoids.
