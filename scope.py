"""Manual routing by ordinal ranges in clauses.csv. No semantic pass/fail labels."""
import csv
from trace import write
groups="""1 1 Application_protocol_definition
1.1 11 Keyword_definitions
1.2 1 Revision_notes
2 1 Negotiation_overview 2 Handshake_overview
2.1 1 Retry_overview
2.2 2 Resumption_configuration
4 2 Message_order
4.2.1 4 Peer_selection
4.2.2 2 Initial_and_retry_sends 5 Version_and_compatibility 7 Version_field 12 Session_identifier 14 Cipher_suite_list 17 Compression_field 21 Extension_parsing
4.2.3 2 Version 5 Random_field 7 Echo_and_selection 9 Compression_field 11 Extensions 19 Version_compatibility
4.2.4 3 Retry_contents 8 Retry_processing 10 Suite_consistency 11 Resumption_configuration 13 Retry_version
4.3 2 Encoding 7 Message_direction 10 Order_and_uniqueness
4.3.1 2 Version_advertisement 14 Server_compatibility 18 Client_version
4.3.2 4 Cookie_and_retry
4.3.3 5 Algorithm_extensions 23 Algorithms_and_certificates
4.3.4 1 Recipient_selection 2 E 3 Server_option
4.3.5 8 Certificate_request_conditions
4.3.6 2 F
4.3.7 2 Group_list 6 Server_group_advertisement
4.3.8 2 A 6 Order_and_subsequence 13 Group_selection 16 Retry 21 Peer_selection
4.3.8.1 1 Group_parameters
4.3.8.2 1 Group_parameters
4.3.9 2 D 6 Server_modes 8 Mode_conditions
4.3.10 16 Early_data_configuration
4.3.11 18 Resumption_configuration
4.3.11.1 1 Resumption_configuration
4.3.11.3 1 Server_processing
4.4.1 1 Server_transmission 3 Client_extensions
4.4.2 6 Request_generation 7 Request_reception 10 Request_conditions
4.5.1 1 Server_certificate 3 B 5 Certificate_position_and_context 7 Certificate_extensions 14 Certificate_list 16 Certificate_type_and_direction
4.5.1.1 7 Optional_certificate_status_extension
4.5.1.2 6 Certificate_selection 8 C 14 Signature_policy
4.5.1.3 7 Certificate_handling
4.5.2 3 Authentication_message_order 9 Signatures
4.5.3 2 Completion_conditions 4 Application_data_timing
4.6 4 Early_data_configuration
4.7.1 5 Ticket_lifecycle 11 Session_resumption 12 Server_validity_period 14 Documented_ticket_disposal 21 Ticket_fields
4.7.2 8 F
4.7.3 12 Key_updates
5 3 Compatibility_control_messages 5 Record_types
5.1 1 Future_extensions 9 Handshake_fragmentation 12 Alert_fragmentation 13 G 14 Application_data_fragmentation 17 Version 19 Length 22 Version_and_plaintext_rules
5.2 5 Record_length
5.3 3 Sequence_numbers
5.4 2 Padding_policy 4 Content_type_conditions 7 Padding_bounds
5.5 3 Usage_limits
6 5 Application_notifications_and_state 10 Alert_semantics
6.1 3 Closure_notification 9 Shutdown_and_application_interaction
6.2 5 Error_reporting 6 Logging_interface 9 Alert_selection
7.1 1 Lifecycle
7.2 1 Lifecycle
7.4.2 4 Algorithms
7.5 4 Exporters
8 5 Early_data_configuration
8.2 5 Server_state
9.1 5 Documented_configuration_scope
9.2 8 Capability_list 11 Extension_dependencies 12 Server_reception 13 C 15 Server_reception
9.3 5 Version_invariants 12 Middleboxes
A.1 1 Client_state_machine
B 1 Encoding_appendix
B.3.1.4 1 Group_registry
C.1 1 Random_sources
C.2 1 Certificate_policy
C.3 1 Implementation_guidance
C.4 5 Multiple_connections_and_tickets
C.5 1 Application_context
E 6 Version_compatibility
E.1 4 Legacy_server
E.2 4 Legacy_client
E.3 3 Early_data_configuration
E.4 1 Compatibility_mode
E.5 12 Cross-version_rules
F.1 2 Property_overview
F.1.1 1 Property_overview
F.1.4 2 Exporters
F.5 5 Early_data_configuration
F.5.1 1 Exporters"""
labels={}
for line in groups.splitlines():
    k,*v=line.split()
    j=1
    for end,label in zip(v[::2],v[1::2]):
        while j<=int(end):
            labels[f'{k}-{j}']=label.replace('_', ' ')
            j+=1
with open('clauses.csv') as fp:
    data=list(csv.reader(fp))[1:]
assert set(labels)=={x[0] for x in data}
from collections import Counter
print(Counter(x for x in labels.values() if len(x)==1))
write('scope','Keyword ID|Assigned topic or case|Review status',[(k,x,'See case notes' if len(x)==1 else 'Topic only') for k,x in labels.items()])
