# TM1637 LED driver: the microcontroller side

Files: tm1637.ml (tm1637_mcu: CLK uio 0, DIO uio 1, open drain), tm1637_test.ml (a behavioural TM1637 written in the bench from the datasheet).
Feature probed: an I2C-like 2-wire bus, but LSB first, no address byte, ACK in the 9th clock (the chip pulls DIO low from the 8th fall to the 9th fall); data, address and display-control commands; key-scan read.

| variant | expressible | checker engine / barrel | slots | words (barrel est / barrel-a compiled) | speed vs standard |
|---|---|---|---|---|---|
| `clocked ~sample:Rise` open-drain line, `Lsb_first`; start/stop by `drive`/`hold` (as dsl/examples/i2c.ml); ACK = `by_receiver [ expect gnd ]`; digits as `stream` + ACK, one send per byte continuing the grid; key byte `by_receiver [ field keys ]` | as-is | pass / pass, "slots 2 (our clock pauses)" | checker 2 (pauses); compiler ">8, our clock runs below top speed" (pauses) | 250 / 146 | 250 kHz bit clock (2 us phases), but the first bit after a start condition, and each digit byte, has a longer low phase on the barrel (pauses 35..121 cycles); without pauses it fits at 124.7 kHz (481 cycles a bit). At the datasheet's 500 kHz max: builds the same way (pauses 53..143 cycles) |

Engine needs: rf_words 7, flags 3, 1 line, 92 program words, 2 transactions.

Bench (interpreter, both checkers): (1) `show` with 6 digits, brightness 4, on: the model sees the frames [40] [C0 3F 06 5B 4F 66 ED] [8C], display RAM = the 6 bytes, control 0x8C, 9 ACKs, 0x40 on the wire LSB first at CLK's rises; (2) `read_keys`: frames [42 F5], keys = 0xF5 (the model drives its key byte on CLK's falls); (3) no device (no ACK): Failed Nack, CLK and DIO released. Bus checks on every run: DIO changes only while CLK is low (except start/stop), CLK phases >= 120 cycles (2 us; PWCLK >= 400 ns), DIO setup and hold >= 100 ns. PASS.

e2e (RTL): FAIL `uio0 #1 (cycle 248): want z at 248 (interval 120 +- 30), got z at 273`: the first bit's CLK release (its rise) comes 25 cycles later on the RTL than in the interpreter. This is the very first transfer (byte 0x40), which the compiler's timing says is on time at 1 slot; it predicts pauses for transfers 1..3 (the bytes after a later start condition: 81 and 89 cycles; between digit bytes: 3), the checker 35..121. So the RTL's first-bit delay is one neither model shows (first divergence; not chased). Harmless to a TM1637, which is static (no minimum clock rate), but the trace comparison flags it.

## Gaps

1. **A fresh transfer after a drive/hold run pauses our clock on the barrel** (compiler). After the start condition (`drive dio low; hold; drive clk low`) the send's first port item is set up only after the hold ends, so the first low phase stretches (compiler: 81 and 89 cycles after the 2nd and 3rd start conditions, 3 between digit bytes, whose 10 ops of loop code sit between the transfers; checker: 35..121). Smallest fix: the lowering queues the next transfer's first item before the hold (its port is idle, its value is known), as it already does for a receive after a wait for its edge (barrel_model's wake_budget). A clock we drive may pause, so it runs; e2e flags it. lang-ext: no.
2. **Start and stop are hand-written drives** (language; minor). As in I2C: the line has no start/stop symbols, so `start_condition`/`stop` are drive/hold sequences, and the stop needs CLK low first (the ACK the chip holds is released at that fall). Works on both targets; this is the I2C idiom, not a TM1637 gap. lang-ext: no.

Classification: dsl-v4 as-is (runs on the barrel with clock pauses); lang-ext: not needed.
