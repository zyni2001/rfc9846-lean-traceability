module
import all tls.Connection.Driver
import all tls.Messages.HelloChecks
import all tls.Messages.Extensions
import all tls.Messages.Authentication
import all tls.Messages.ClientHello
import all tls.Messages.KeyExchange
import all tls.Records.Input
import all tls.Records.Output
import all tls.Records.Protection
import all tls.Records.Keys
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Alerts
import all tls.Config
import all tls.Connection
import all tls.Client
import all Endian
import all Partial
import all tls.Random
import all tls.ClientComp
import all tls.Connection.State
import all tls.Messages

open Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tlsext.Presentation Spec.Tlsrecord


def clientState (cfg : Config) (k : TrafficKeys) : State :=
  {cfg, rng := Rng.empty, stage := .connected, records := {readKeys := some k, writeKeys := some k}}


example (cfg : Config) (k : TrafficKeys) (env : Env) :
    ((markFailed none).run env).run (clientState cfg k) =
      pure ((), {clientState cfg k with stage := .failed, status.error := true, events := [.failed none]}) := by
  rfl

example (cfg : Config) (k : TrafficKeys) :
    errorCode {clientState cfg k with alerts := {serverClose := .atAlert, lastIgnoredAlert := some 90}} 0 = 5 := by
  rfl

example (cfg : Config) (k : TrafficKeys) :
    errorCode {clientState cfg k with alerts := {serverClose := .atAlert}} 0 = 6 := by
  rfl

example (cfg : Config) (k : TrafficKeys) :
    RecordLayer.dropsCCS (clientState cfg k).records = true := by
  rfl

example (cfg : Config) (k : TrafficKeys) :
    RecordLayer.dropsCCS { (clientState cfg k).records with receivedKeyUpdate := true } = false := by
  rfl

example (cfg : Config) (k : TrafficKeys) :
  State.handshakeDone {clientState cfg k with received.messagePosition := .inside} = false := by
  rfl

example (cfg : Config) (k : TrafficKeys) :
  State.handshakeDone (clientState cfg k) = true := by
  rfl

