# Frame channels

Instantiate `Channel.Make` once per direction. Set `entries` to 256, 512,
1024 or 2048 and `width` to 8 or 16 at elaboration. An 8-bit channel uses
both bytes of every row, so 1024 rows hold a 1500-byte Ethernet payload.
`create` uses synchronous RAM. For synthesis pass an adapter to
`create_with_sram` that connects the functional A port and ties off the
chosen macro's test pins. The two masked lanes share one address and
enable. No read occurs during a write.

A sender samples `data_out` and asserts `read` on the same edge. Use
`has_data o ~words` for unread words, and `has_room o ~words` for free
words. A read of an empty channel returns zero. Commit includes a
simultaneous read. Rewind takes priority and restores the first
uncommitted word for the very next cycle. A receiver can push every
cycle with room. A full channel drops a push even if a pop coincides.

## Host access

Offsets are relative to `base`. Reads preview the addressed byte one
cycle later. Only a DATA strobe advances the byte position.

| Offset | Meaning |
| --- | --- |
| 0 | Write from-host or read to-host, low byte first |
| 1–2 | Uncommitted level in words, low byte first |
| 3–4 | Free words, low byte first |
| 5 | Bit 0 safe for one DATA strobe, bit 1 overflow, bit 2 underrun, bit 3 high byte next |

Write ones to clear errors at offset 5. Counts are live, with no snapshot
across reads. A partial 16-bit transfer changes neither count.

Poll status bit 0 before each byte. Once set it remains safe until the
transfer. A synchronous master can instead use `host_ready` in the
strobe cycle, including when the queued write drains on that edge.
An access without readiness sets an error and leaves position unchanged.

The engine waits **zero cycles** for arbitration. From-host, a queued
write can be delayed indefinitely by repeated reads and rewinds. Starting
at the head with a full ring and the last word queued, sequential reads
fetch at most capacity minus two other words before forwarding the queued
word and draining it. An initial rewind can add one more fetch. To-host,
after a conflicting pop and push leave an uncached head, each further
accepted push consumes one free word. With R free words the head is ready
within R + 1 cycles, including the fetch.

## Area and verification

`hw/area.sh` black-boxes the SRAM. For 1024 rows and 8-bit words the
IHP standard-cell estimates before placement are as follows.

| Direction | Flops | Logic µm² | Logic + one SRAM µm² |
| --- | ---: | ---: | ---: |
| From host | 65 | 8,732 | 88,406 |
| To host | 44 | 5,545 | 85,219 |

TT single-port macro areas are 28,127 µm² for 256×16, 45,309 µm² for
512×16 and 79,674 µm² for 1024×16. No 2048×16 figure was supplied.

`formal/channel.sby` checks both 256-row byte channels for 12 steps
including initial clear. This is bounded verification. The Cyclesim
tests cover full rings, pointer wrap and 16-bit bus transfers separately.
